"""Count covers of the doubled K7 by projections of seven color pairs."""
from collections import Counter, defaultdict
from itertools import combinations
from math import prod
from pathlib import Path
import sys


def row_catalogue():
    edges = list(combinations(range(7), 2))
    tri = [sum(1 << edges.index(e) for e in combinations(triple, 2))
           for triple in combinations(range(7), 3)]
    rows = defaultdict(list)
    for choice in combinations(range(21), 6):
        degree = [0] * 7
        mask = 0
        for e in choice:
            a, b = edges[e]
            degree[a] += 1
            degree[b] += 1
            mask |= 1 << e
        if max(degree) != 2:
            continue
        missing = tuple(i for i in range(7) for _ in range(2 - degree[i]))
        no_triangle = not any(mask & t == t for t in tri)
        rows[missing, no_triangle].append(mask)
    return rows


def partial(rows):
    counts = {(0, 0): 1}
    for options in rows:
        after = Counter()
        for (used, twice), count in counts.items():
            for row in options:
                if twice & row == 0:
                    after[used | row, twice | (used & row)] += count
        counts = after
    return counts


def count(targets, exceptions):
    rows = row_catalogue()
    pairs = [tuple(sorted((i, (v-2)//2))) for i, v in enumerate(targets)]
    total = 0
    all_edges = (1 << 21) - 1
    for special in combinations(range(7), exceptions):
        options = sorted((rows[pair, i in special] for i, pair in enumerate(pairs)), key=len)
        # Balance the two products before counting the two sides independently.
        left, right = [], []
        for group in reversed(options):
            side = left if prod(map(len, left)) <= prod(map(len, right)) else right
            side.append(group)
        a, b = partial(left), partial(right)
        total += sum(n * b.get((all_edges ^ twice, all_edges ^ used), 0)
                     for (used, twice), n in a.items())
    return total


if __name__ == '__main__':
    data = Path(sys.argv[1]).read_text().splitlines()
    print(count(list(map(int, data[int(sys.argv[2])].split()[1:])), int(sys.argv[3])))
