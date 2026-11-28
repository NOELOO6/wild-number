"""Component moments with one or two specified free triples and a random reserved set."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
from math import comb, prod
from pathlib import Path
from typing import NamedTuple
import argparse
import os
import subprocess
import tempfile

from small_components import SCALE, avoidance_table, distinct_interval, table_envelope
from check import completions, connected
from singleton_cuts import covered_masses
from small_source import census, covered_singles, interference, pair_cell_sizes


@cache
def signatures(planted):
    """Matching edges within the root and the specified triples."""
    sizes = (1,) + (3,)*planted
    cells = tuple(combinations_with_replacement(range(len(sizes)), 2))
    result = []

    def visit(index, remaining, counts):
        if index == len(cells):
            result.append((counts, remaining))
            return
        a, b = cells[index]
        limit = remaining[a]//2 if a == b else min(remaining[a], remaining[b])
        for k in range(limit+1):
            rest = list(remaining)
            rest[a] -= k
            rest[b] -= k
            visit(index+1, tuple(rest), counts+(k,))

    visit(0, sizes, ())
    return cells, result


def draw_reserved(n, planted, cells, counts, exposed):
    size = n % 3
    reserve = planted+1
    # Only the presence of an internal edge is needed for joining the blocks.
    edges = tuple(edge for edge, count in zip(cells, counts) if count)

    def draw(i, ends, joined, probability):
        if i == size:
            yield ends, joined, probability
            return
        pool = n-3*planted-i
        free = pool-sum(ends)
        if free:
            yield from draw(i+1, ends[:-1]+(ends[-1]+1,), joined, probability*F(free, pool))
        for group, count in enumerate(ends):
            if count:
                rest = list(ends)
                rest[group] -= 1
                yield from draw(i+1, tuple(rest), joined+((group, reserve),),
                                probability*F(count, pool))

    yield from draw(0, exposed+(0,), edges, F(1))


class Group(NamedTuple):
    ends: int
    flags: int
    planted: int


def contracted(ends, edges, planted, size):
    reserve = planted+1
    parent = list(range(reserve+1))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    for a, b in edges:
        parent[root(a)] = root(b)
    special = ((reserve, reserve) if size == 2 else (0, reserve)) in edges
    groups = defaultdict(lambda: [0, 0, 0])
    for i, count in enumerate(ends):
        if special and (i == reserve or (size == 1 and i == 0)):
            continue
        group = groups[root(i)]
        group[0] += count
        group[1] += 1 if i == 0 else (2 if i == reserve else 0)
        group[2] += int(0 < i < reserve)
    return special, tuple(sorted(Group(*g) for g in groups.values()))


class Side(NamedTuple):
    mask: int
    ends: tuple
    flags: int
    planted: int


@cache
def component_counts(n, planted, special, groups):
    """Count a small connected component, or the two components of a singleton correction."""
    size, t = n % 3, n//3
    free = t-planted
    total_ends = sum(g.ends for g in groups)
    denominator = completions(total_ends, free)
    if not denominator:
        return {}
    sides = []
    for mask in range(1 << len(groups)):
        used = [g for i, g in enumerate(groups) if mask >> i & 1]
        sides.append(Side(mask, tuple(g.ends for g in used), sum(g.flags for g in used),
                          sum(g.planted for g in used)))
    easy_sizes = (1, 2) if n == 35 else ((1,) if size == 1 else ())
    result = defaultdict(F)
    for side in sides:
        outside = total_ends-sum(side.ends)
        for j in range(1, t//2+1):
            if j == 1 and side.flags == 1:
                continue
            if j in easy_sizes and side.flags == 2+(size+j)%2:
                continue
            take = j-side.planted
            if 0 <= take <= free:
                ways = (comb(free, take)*connected(take, side.ends, True)
                        * completions(outside, free-take))
                result[j, side.planted] += F(ways*(2 if special else 1),
                                              denominator*(1+(2*j == t)))
    for easy_size in (() if special else easy_sizes):
        for easy in sides:
            if easy.flags != 2+(size+easy_size)%2 or easy.planted > easy_size:
                continue
            take = easy_size-easy.planted
            count = comb(free, take)*connected(take, easy.ends, True)
            if not count:
                continue
            for side in sides:
                if side.mask & easy.mask:
                    continue
                outside = total_ends-sum(easy.ends)-sum(side.ends)
                remaining = t-easy_size
                for j in range(1, remaining//2+1):
                    if j == 1 and side.flags == 1:
                        continue
                    other = j-side.planted
                    if 0 <= other <= free-take:
                        ways = (count*comb(free-take, other)*connected(other, side.ends, True)
                                * completions(outside, free-take-other))
                        result[easy_size+j, easy.planted+side.planted] += F(
                            ways, denominator*(1+(2*j == remaining)))
    return dict(result)


def profiles(n, planted):
    cells, rows = signatures(planted)
    result = {}
    for counts, ends in rows:
        sums = defaultdict(F)
        for rest, edges, prob in draw_reserved(n, planted, cells, counts, ends):
            special, groups = contracted(rest, edges, planted, n % 3)
            for key, value in component_counts(n, planted, special, groups).items():
                sums[key] += prob*value
        result[counts] = sums
    return result


def two_inside(n, j, rows):
    """Maximize over color populations with six root edges and fifteen ordinary edges."""
    cells, _ = signatures(2)
    gains = defaultdict(dict)
    for counts, mass in rows.items():
        left, right = (counts[cells.index((0, i))] for i in (1, 2))
        closed = left*counts[cells.index((1, 1))]+right*counts[cells.index((2, 2))]
        root_edge = left+right
        ordinary = sum(counts)-root_edge
        rates = gains[root_edge, closed]
        rates[ordinary] = max(rates.get(ordinary, 0), mass.get((j, 2), 0))

    @cache
    def best(root_edge, closed, count, budget):
        if count == 0:
            return F(0) if budget == 0 else None
        values = []
        for degree, gain in gains[root_edge, closed].items():
            if degree <= budget:
                rest = best(root_edge, closed, count-1, budget-degree)
                if rest is not None:
                    values.append(rest+gain)
        return max(values, default=None)

    values = []
    for closers in range(2, 7):
        for a in range(16):
            for b in range(16-a):
                terms = (best(0, 0, n-6, a), best(1, 0, 6-closers, b),
                         best(1, 1, closers, 15-a-b))
                if all(v is not None for v in terms):
                    values.append(sum(terms))
    return max(values)


def estimate(n, executable, pair_rows=None):
    size, t, u = n % 3, n//3, 3*(n//3)
    if n not in (35, 41, 49):
        raise ValueError("The certified orders are 35, 41 and 49.")
    labels = comb(n, 2)
    base = next(iter(profiles(n, 0).values()))
    first, second = profiles(n, 1), profiles(n, 2)
    p1 = F(t, comb(n, 3))
    p2 = p1*F(t-1, comb(n-3, 3))
    shapes = [(j, n*mass, p2*two_inside(n, j, second)) for (j, _), mass in base.items() if mass]
    covers, all_excluded = covered_masses(n) if size == 1 else ([], 0)
    covers = [(q, mass*prod(min(F(1), F(3, 3*k-2)) for k in range(2, t-q//3)))
              for q, mass in covers]
    sizes = {u, *(u-3*j for j, *_ in shapes), *(q for q, _ in covers)}
    if n == 35:
        covers, all_excluded = covered_singles(n)
        sizes.update(q for q, _ in covers)
        sizes.update(q for cells in pair_cell_sizes for q in cells if q)
        sizes.add(n)
        if pair_rows is None:
            raise ValueError("K35 needs the ordered-color-pair census.")
    tables = {q: avoidance_table(executable, n, 1, q, incidence=True) for q in sizes}

    @cache
    def bounds(q, lo, hi):
        return table_envelope(tables[q], lo, hi)

    worst = None
    for m in range((labels+2)//3, labels+1):
        if n == 35 and tables[n][m][0] > tables[n][m][1]:
            continue
        env = {q: bounds(q, *distinct_interval(n, 1, n, labels, m, q)) for q in sizes}
        full = env[u].lower_mean(F(m*comb(n-3, size), comb(n, size)))
        if n == 35:
            full = max(full, F(tables[n][m][0], SCALE))
        ordered = min(m*(m-1), m*(m+8)-F(9*m*m, n))
        charge = F(0)
        for j, mass, pair_bound in shapes:
            inside = outside = F(0)
            for (_, root_edge, internal), row in first.items():
                if root_edge and internal:
                    count = labels
                elif root_edge or internal:
                    count = 3*m-labels
                else:
                    count = m*(n-6)+labels
                inside += count*row.get((j, 1), 0)*p1
                outside += count*row.get((j, 0), 0)*p1
            q = u-3*j
            bound = env[q]
            mean = outside*comb(q-1, 2)/mass
            charge += mass*bound.upper_mean(mean)
            hit = inside/j
            if inside:
                pairs = ordered*pair_bound
                y = pairs//inside
                hit = max(hit, ((2*y+2)*inside-pairs)/((y+1)*(y+2)))
            charge -= bound.bottom*hit
        charge += sum(mass*env[q].top for q, mass in covers)
        if n == 35:
            charge += interference(n, pair_rows, env)
        margin = full-charge/2-all_excluded
        if worst is None or margin < worst[0]:
            worst = margin, m
    return worst


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orders", nargs="*", type=int, default=[35, 41, 49])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        executable = Path(temp)/"avoidance"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2", "-Wall", "-Wextra",
                        "-fsanitize=undefined", "-fno-sanitize-recover=all",
                        str(Path(__file__).with_name("avoidance.cpp")), "-o", str(executable)],
                       check=True)
        pair_rows = None
        if 35 in args.orders:
            pair_rows = census(temp)
        for n in args.orders:
            margin, m = estimate(n, executable, pair_rows)
            assert margin > 0
            print(f"K{n}: {int(margin*1_000_000)} repairable layouts per million, worst m={m}",
                  flush=True)


if __name__ == "__main__":
    main()
