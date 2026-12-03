"""Enumerate the two fixed-vertex stars allowed by the ring parity theorem."""
from collections import Counter
from itertools import permutations
from math import factorial, prod
from pathlib import Path


def cycle_masks(p):
    unused = (1 << len(p)) - 1
    cycles = []
    while unused:
        start = (unused & -unused).bit_length() - 1
        mask = 0
        i = start
        while not (mask >> i) & 1:
            mask |= 1 << i
            i = p[i]
        assert i == start
        unused ^= mask
        cycles.append(mask)
    return cycles


def conjugacy_size(positive, negative):
    m = sum(positive) + sum(negative)
    stabilizer = prod((2 * length) ** count * factorial(count)
                     for cycles in (positive, negative)
                     for length, count in Counter(cycles).items())
    return 2 ** m * factorial(m) // stabilizer


def main():
    types = Counter()
    for p in permutations(range(7)):
        cycles = cycle_masks(p)
        fixed = sum(1 << i for i, j in enumerate(p) if i == j)
        for signs in range(128):
            # A fixed ring must exchange endpoints because the partners of
            # the two fixed vertices in the same color are distinct.
            if signs & fixed != fixed:
                continue
            positive, negative = [], []
            for mask in cycles:
                part = negative if (mask & signs).bit_count() % 2 else positive
                part.append(mask.bit_count())
            types[tuple(sorted(positive)), tuple(sorted(negative))] += 1
    assert len(types) == 45 and sum(types.values()) == 391285
    assert all(count == conjugacy_size(*key) for key, count in types.items())
    feasible = {key: count for key, count in types.items() if len(key[1]) % 2 == 0}
    marked = sum(1 + len(set(a)) + len(set(b)) for a, b in feasible)
    assert (len(feasible), sum(feasible.values()), marked) == (21, 195642, 70)
    # Match the mathematical cycle types to the explicit full colorings.
    representatives = []
    for line in Path(__file__).with_name('star-frames.txt').read_text().splitlines():
        _, *targets = map(int, line.split())
        assert len(targets) == 7 and all(2 <= t < 16 for t in targets)
        p = [(t - 2) // 2 for t in targets]
        assert sorted(p) == list(range(7))
        signs = sum((t % 2) << i for i, t in enumerate(targets))
        assert all(i != j or (signs >> i) & 1 for i, j in enumerate(p))
        positive, negative = [], []
        for cycle in cycle_masks(p):
            side = negative if (cycle & signs).bit_count() % 2 else positive
            side.append(cycle.bit_count())
        representatives.append((tuple(sorted(positive)), tuple(sorted(negative))))
    assert len(representatives) == len(set(representatives)) == 21
    assert set(representatives) == set(feasible)
    for (a, b), count in sorted(feasible.items()):
        print('positive', a, 'negative', b, 'labeled stars', count)
    print('21 parity-allowed signed cycle types, 195642 labeled stars, 70 marked types')


if __name__ == '__main__':
    main()
