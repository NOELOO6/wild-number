"""Count labeled completions over seven projected rows or their analogues in other orders."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path


def lift_count(targets, rows):
    """Return the number of lifts and the number of row-component graph components.

    Row i has fixed spokes at low endpoint i and at the endpoint encoded by targets[i]
    (vertices zero and one are the axes). Each row is a set of unordered ring pairs.
    """
    m = len(targets)
    assert len(rows) == m
    assert sorted((v - 2) // 2 for v in targets) == list(range(m))
    occurrences = defaultdict(list)
    charges = []
    paths = 0
    for i, (target, edges) in enumerate(zip(targets, rows)):
        j, bit = divmod(target - 2, 2)
        assert i != j or bit == 1
        adjacency = [set() for _ in targets]
        for a, b in edges:
            assert 0 <= a < b < m and b not in adjacency[a]
            adjacency[a].add(b)
            adjacency[b].add(a)
        assert all(len(nbrs) == 2 - int(v == i) - int(v == j)
                   for v, nbrs in enumerate(adjacency))
        seen = set()
        for v, nbrs in enumerate(adjacency):
            if not nbrs or v in seen:
                continue
            stack = [v]
            component = set()
            while stack:
                u = stack.pop()
                if u not in component:
                    component.add(u)
                    stack.extend(adjacency[u] - component)
            seen.update(component)
            segment = [(a, b) for a in component for b in adjacency[a] if a < b]
            path = i != j and i in component
            assert (i in component) == (j in component)
            paths += path
            # At each internal ring the two port bits are opposite. At the ends of
            # a path their xor is the xor of the two prescribed spoke bits.
            charges.append((len(segment) - path + bit * path) % 2)
            for e in segment:
                occurrences[e].append(len(charges) - 1)

    assert set(occurrences) == set(combinations(range(m), 2))
    neighbors = [set() for _ in charges]
    for pair in occurrences.values():
        a, b = pair
        assert a != b
        neighbors[a].add(b)
        neighbors[b].add(a)
        charges[b] ^= 1  # The second occurrence must use the opposite phase.
    seen = set()
    components = 0
    feasible = True
    for start in range(len(charges)):
        if start in seen:
            continue
        stack = [start]
        components += 1
        parity = 0
        while stack:
            v = stack.pop()
            if v not in seen:
                seen.add(v)
                parity ^= charges[v]
                stack.extend(neighbors[v] - seen)
        feasible &= parity == 0
    exponent = len(occurrences) - paths + components
    return (2 ** exponent if feasible else 0), components


def direct_count(targets, rows):
    """Check small inputs by building actual matchings and joining disjoint edge orbits."""
    ring_edges = {e: i for i, e in enumerate(combinations(range(len(rows)), 2))}
    choices = []
    for i, (target, edges) in enumerate(zip(targets, rows)):
        row = sorted(edges)
        counts = Counter()

        def match(k, used, orbits):
            if k == len(row):
                counts[orbits] += 1
                return
            a, b = row[k]
            for u in (2*a, 2*a+1):
                for v in (2*b, 2*b+1):
                    bits = (1 << u) | (1 << v)
                    if used & bits == 0:
                        orbit = 2 * ring_edges[a, b] + ((u ^ v) & 1)
                        match(k+1, used | bits, orbits | (1 << orbit))

        match(0, (1 << (2*i)) | (1 << (target-2)), 0)
        choices.append(counts)
    full = (1 << (2 * len(ring_edges))) - 1

    def join(pending, used):
        if len(pending) == 1:
            return pending[0][full ^ used]
        available = [[(s, n) for s, n in opts.items() if not s & used] for opts in pending]
        k = min(range(len(available)), key=lambda j: len(available[j]))
        rest = pending[:k] + pending[k+1:]
        return sum(n * join(rest, used | s) for s, n in available[k])

    return join(choices, 0)


def projected_rows(words):
    rows = []
    for word in words:
        partners = [(word >> (4*v)) & 15 for v in range(16)]
        rows.append({((v-2)//2, (w-2)//2) for v, w in enumerate(partners) if 2 <= v < w})
    return rows


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--direct', type=int, default=0,
                        help='also check this many sample palettes by explicit matching enumeration')
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    targets = [list(map(int, line.split()[1:])) for line in
               (base/'star-frames.txt').read_text().splitlines()]
    samples = (base/'star-palettes.txt').read_text().splitlines()
    # These two doubled K7 covers both pass star parity and the degree checks.
    # The first repeats an isolated triangle in rows 3 and 4. The second
    # repeats a four-cycle in rows 4 and 5 and admits half a million lifts.
    ring_edges = list(combinations(range(7), 2))
    for frame, masks, expected in [
        (0, [347392, 176176, 558612, 1835075, 1245251, 21132, 10664], 0),
        (1, [1134976, 176176, 394392, 82722, 1574981, 788549, 42506], 524288),
    ]:
        rows = [{e for bit, e in enumerate(ring_edges) if mask >> bit & 1} for mask in masks]
        assert lift_count(targets[frame], rows) == (expected, 2)
        assert direct_count(targets[frame], rows) == expected
    components = Counter()
    for n, line in enumerate(samples):
        frame, *words = map(int, line.split())
        star = targets[frame]
        rows = projected_rows(words)
        count, c = lift_count(star, rows)
        assert count > 0
        components[c] += 1
        changed = star.copy()
        i = next(i for i, t in enumerate(star) if (t-2)//2 != i)
        changed[i] ^= 1
        assert lift_count(changed, rows)[0] == 0
        if n < args.direct:
            assert count == direct_count(star, rows)
            assert direct_count(changed, rows) == 0
    print(f'{len(samples)} positive and {len(samples)} negative projections. '
          f'Component counts {dict(sorted(components.items()))}. '
          f'Explicit enumeration on {min(args.direct, len(samples))} of each.')
