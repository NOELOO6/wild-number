"""Find integer separating inequalities for two proposed score-40 blockers.

Run with a frame index from two-centers-frames.txt and an output directory.
The search uses SciPy to propose prices. Every saved price is independently
evaluated on the complete collection of matching rows using integer arithmetic.
"""
import argparse
import gzip
from functools import cache
from itertools import combinations, permutations
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix, vstack

BASE = Path(__file__).resolve().parent.parent
EDGES = list(combinations(range(7), 2))
EXTERIOR = tuple(range(9))
LABELS = (0, 1, 2, 3, 5, 6, 7)
TRIPLES = sorted(sum(1 << v for v in t) for t in combinations(EXTERIOR, 3))
SPLITS = sorted(sum(1 << v for v in t) for t in combinations(range(1, 7), 3) if 1 in t)
KINDS = ((3, 4), (3, 3), (2, 4), (2, 3), (1, 3), (1, 2), (0, 4), (0, 3))
PROFILES = ("00021030", "10010121", "10011120", "20000211", "20001210")


def points(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def bitset(vertices):
    return sum(1 << v for v in vertices)


def move(triples, order):
    return frozenset(sum(1 << i for i, v in enumerate(order) if t >> v & 1) for t in triples)


def blockers(pattern, order):
    return move(pattern, (8, 4) + LABELS), move(pattern, (4, 8) + order)


def role(edge, part):
    vertices = bitset(EDGES[edge])
    if vertices & 1:
        return 0 if vertices & part else 1
    if vertices & part == vertices:
        return 2
    return 3 if vertices & part else 4


def narrow(frame, part):
    counts = [0] * 8
    for left, right in frame:
        pair = tuple(sorted((role(left, part), role(right, part))))
        if pair not in KINDS:
            return False
        counts[KINDS.index(pair)] += 1
    return ''.join(map(str, counts)) in PROFILES


def inputs(index):
    numbers = (BASE / 'two-centers-frames.txt').read_text().splitlines()[index].split()
    frame = [divmod(int(value), 22) for value in numbers]
    splits = [s for s in SPLITS if narrow(frame, s) or narrow(frame, s ^ 126)]
    if len(splits) != 2:
        raise ValueError("The frame must have exactly two narrow splits.")
    used = {edge for pair in frame for edge in pair}
    colors = frame + [(edge,) for edge in range(21) if edge not in used]
    with gzip.open(BASE / 'cert43.blocks.gz', 'rt') as stream:
        catalogue = [list(map(int, line.split())) for line in stream if line.strip()]
    pattern = [row for row in catalogue if len(row) <= 40][68]
    return colors, splits, pattern


@cache
def reference(color):
    fixed = [EDGES[e] for e in color]
    interior = sorted(set(range(7)).difference(v for edge in fixed for v in edge))
    exterior = list(range(7, 16))
    tail = exterior[len(interior):]
    matching = fixed + list(zip(interior, exterior)) + list(zip(tail[::2], tail[1::2]))
    return interior, [bitset(edge) for edge in matching]


@cache
def marks(color, split):
    _, matching = reference(color)
    return frozenset(t for t in TRIPLES if any(
        all(edge & cut in (0, edge) for edge in matching)
        for cut in (1 | t << 7, 65408 ^ (t << 7), split | t << 7, (126 ^ split) | t << 7)
    ))


def cells(placements):
    positions = np.array(placements)
    counts = np.zeros((len(placements), 512), np.int16)
    for i in range(positions.shape[1]):
        counts |= ((np.arange(512)[None, :] >> positions[:, i, None] & 1) << i).astype(np.int16)
    return counts


def projected_rows(colors, splits, n):
    placements = list(permutations(EXTERIOR, n))
    positions = np.array(placements)
    bins = cells(placements)
    pairs = list(combinations(range(n), 2))
    capacity = 15 + 7 * n + len(pairs)
    size = 1 << n
    rows = []
    for c, color in enumerate(colors):
        interior, matching = reference(color)
        data = np.zeros((len(placements), capacity + 3 * size), np.int32)
        data[:, c] = 1
        for j in range(n):
            for rank, vertex in enumerate(interior):
                data[:, 15 + 7 * j + vertex] = positions[:, j] == rank
        for k, (i, j) in enumerate(pairs):
            edge = (1 << (7 + positions[:, i])) | (1 << (7 + positions[:, j]))
            data[:, 15 + 7 * n + k] = np.isin(edge, matching)
        first, second = [marks(color, s) for s in splits]
        for k, targets in enumerate((first, second, first | second)):
            for t in targets:
                data[np.arange(len(data)), capacity + size * k + bins[:, t]] += 1
        rows.append(np.unique(data, axis=0))
    return rows, capacity


def projected_price(rows, matrix, capacity, demand):
    rhs = np.r_[np.ones(capacity), demand]
    bounds = [(-1, 1)] * capacity + [(-1, 0)] * len(demand)
    result = linprog(rhs, A_ub=-matrix, b_ub=np.zeros(matrix.shape[0]), bounds=bounds)
    if not result.success:
        raise RuntimeError(result.message)
    if result.fun >= -1e-7:
        return None
    for scale in (1, 2, 3, 4, 6, 8, 12, 16, 24, 48, 120, 256, 1024, 8192, 65536):
        price = np.rint(result.x * scale).astype(np.int64)
        price[:15] = 0
        limit = sum(np.min(r @ price) for r in rows) - sum(price[:capacity])
        if price[capacity:] @ demand < limit:
            return price[15:], limit
    raise RuntimeError("Could not round the separating price.")


def projected_demand(pattern, orders, n):
    placements = [(0, 1) + other for other in combinations(range(2, 9), n - 2)]
    bins = cells(placements)
    def distribution(triples, row):
        return tuple(np.bincount(bins[row, list(triples)], minlength=1 << n))
    demands = {}
    for order in orders:
        p, q = blockers(pattern, order)
        demands[order] = [distribution(p, i) + distribution(q, i) + distribution(p | q, i)
                          for i in range(len(placements))]
    return demands


def screen(colors, splits, pattern, orders, n):
    rows, capacity = projected_rows(colors, splits, n)
    matrix = csr_matrix(np.vstack(rows))
    demands = projected_demand(pattern, orders, n)
    values = np.array(sorted({d for bucket in demands.values() for d in bucket}), dtype=np.int64)
    ids = {tuple(v): i for i, v in enumerate(values)}
    eliminated = np.zeros(len(values), dtype=bool)
    tested, prices, remaining = set(), [], []
    for order in orders:
        candidates = [ids[d] for d in demands[order]]
        if any(eliminated[i] for i in candidates):
            continue
        for i in candidates:
            if i in tested:
                continue
            tested.add(i)
            rule = projected_price(rows, matrix, capacity, values[i])
            if rule is not None:
                price, limit = rule
                prices.append(price.tolist())
                eliminated |= values @ price[capacity-15:] < limit
                break
        if not any(eliminated[i] for i in candidates):
            remaining.append(order)
    remaining = [p for p in remaining if not any(eliminated[ids[d]] for d in demands[p])]
    return remaining, prices


def orbit_representatives(pattern, orders):
    symmetries = []
    for perm in permutations(LABELS):
        mapping = list(EXTERIOR)
        for x, y in zip(LABELS, perm):
            mapping[x] = y
        if move(pattern, mapping) == frozenset(pattern):
            symmetries.append(mapping)
    return sorted({min(tuple(g[p[LABELS.index(h[i])]] for i in LABELS)
                       for g in symmetries for h in symmetries) for p in orders})


@cache
def completions(count):
    placements = []
    for p in permutations(EXTERIOR):
        pairs = tuple(zip(p[count::2], p[count+1::2]))
        if all(a < b for a, b in pairs) and list(pairs) == sorted(pairs):
            placements.append(p)
    v = np.array(placements, dtype=np.uint16)
    images = np.array([sum(1 << v[:, j] for j in points(t)) for t in TRIPLES], dtype=np.uint16).T
    return v, images


def full_rows(colors, splits, pattern, order):
    p, q = blockers(pattern, order)
    lookup = np.full((2, 512), 190, np.int32)
    for n, target in enumerate((p, q)):
        for j, t in enumerate(sorted(target)):
            lookup[n, t] = 114 + 38*n + j
    edge_ids = np.zeros((9, 9), np.int32)
    for i, (x, y) in enumerate(combinations(EXTERIOR, 2)):
        edge_ids[x, y] = edge_ids[y, x] = 78+i
    minimum, raw = [], []
    for color in colors:
        interior, _ = reference(color)
        perm, images = completions(len(interior))
        a, b = [images[:, [TRIPLES.index(t) for t in marks(color, s)]] for s in splits]
        first, second = lookup[0, a], lookup[1, b]
        qa, qb = (first == 190).sum(axis=1), (second == 190).sum(axis=1)
        minimum.append(int(np.min(qa + qb)))
        raw.append((interior, perm, first, second, qa, qb))
    result = []
    for c, (interior, perm, first, second, qa, qb) in enumerate(raw):
        keep = (qa <= 2) & (qb <= 2) & (qa + qb <= 4 - sum(minimum) + minimum[c])
        v = perm[keep]
        outside = edge_ids[v[:,len(interior)::2], v[:,len(interior)+1::2]]
        result.append(np.column_stack((np.full(len(v), c), 15+9*np.array(interior)+v[:,:len(interior)],
                                       outside, first[keep], second[keep])).astype(np.int32))
    return result, minimum


def restricted_matrix(rows, selected):
    matrices = []
    for source, indices in zip(rows, selected):
        r = source[sorted(indices)]
        ix, j = np.nonzero(r < 190)
        matrices.append(coo_matrix((np.ones(len(ix)), (ix, r[ix,j])), shape=(len(r),190)).tocsr())
    return vstack(matrices)


def full_price(rows, steps):
    if any(len(r) == 0 for r in rows):
        return [0]*175
    rng = np.random.default_rng(876)
    selected = [set(rng.integers(0, len(r), min(100,len(r))).tolist()) for r in rows]
    for _ in range(steps):
        matrix = restricted_matrix(rows, selected)
        result = linprog(np.ones(190), A_ub=-matrix, b_ub=np.zeros(matrix.shape[0]),
                         bounds=[(-1,1)]*114 + [(-1,0)]*76)
        if not result.success:
            raise RuntimeError(result.message)
        if result.fun >= -1e-7:
            return None
        price = np.r_[result.x,0]
        added = False
        for r, indices in zip(rows, selected):
            value = price[r].sum(axis=1)
            violated = np.flatnonzero(value < -1e-7)
            sample = min(10,len(violated))
            if sample:
                added = True
                indices.update(violated[np.argpartition(value[violated],sample-1)[:sample]].tolist())
                indices.update(rng.choice(violated,sample,replace=False).tolist())
        if not added:
            for scale in (32,1024,65536,10**6):
                exact = np.rint(price*scale).astype(np.int64)
                exact[:15] = 0
                if sum(np.min(exact[r].sum(axis=1)) for r in rows) > sum(exact):
                    return exact[15:190].tolist()
            raise RuntimeError("Could not round the full price.")
    return None


def write_rows(path, items):
    path.write_text(''.join(' '.join(map(str,row))+'\n' for row in items))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('index',type=int)
    parser.add_argument('output',type=Path)
    args = parser.parse_args()
    colors, splits, pattern = inputs(args.index)
    out = args.output / f'frame-{args.index:02}'
    out.mkdir(parents=True,exist_ok=True)
    orders = list(permutations(LABELS))
    for n in (2,3):
        orders, prices = screen(colors,splits,pattern,orders,n)
        write_rows(out / f'cells-{n}.txt',prices)
        print(f'{n} named vertices: {len(orders)} placements survive',flush=True)
    exact, open_cases = [], []
    for order in orbit_representatives(pattern,orders):
        rows, lower = full_rows(colors,splits,pattern,order)
        price = full_price(rows,64)
        if price is None:
            open_cases.append(order)
        else:
            exact.append(list(order)+lower+price)
    write_rows(out / 'exact.txt',exact)
    write_rows(out / 'open.txt',open_cases)
    print(f'{len(exact)} exact exclusions and {len(open_cases)} open representatives',flush=True)


if __name__ == '__main__':
    main()
