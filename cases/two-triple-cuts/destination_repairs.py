"""Bidirectional repair census with the small shore of each failure marked."""
from fractions import Fraction
from math import comb, lcm
from itertools import combinations
from conditional_swaps import cut_transitions
from cut_transfer import first_supports, partitions, rooted
from repair_distribution import bridge_counts, pairings

SHORES = range(3, 9)
THRESHOLDS = (366, 454, 526, 576, 612, 630)
MARGIN = Fraction(64800, 1000000)


def transfer_table(parts):
    largest = (2*sum(parts)-1) // 6
    supports = first_supports(parts)
    raw = [[0] * (largest+1)]
    for size in range(1, largest+1):
        _, changes = cut_transitions(parts, size, supports)
        raw.append(changes)
    return [[min(raw[a][b], raw[b][a]) for b in range(largest+1)]
            for a in range(largest+1)]


def repair_deficit(size, threshold):
    """Total shortfall below threshold among connected two-shore pairings of this size."""
    a = size if size % 2 else 17-size
    b = 17-a
    shortfall = 0
    for left, x in bridge_counts((0, 1, 0, a)).items():
        for right, y in bridge_counts((0, 0, 0, b)).items():
            repairs = 9*a*b - (2*left-1)*2*right
            shortfall += max(0, threshold-repairs) * comb(17, a) * x * y
    return shortfall


def price(tables, kept, first_long):
    scale = lcm(*(q-kept for q in THRESHOLDS))
    weights = [scale//(q-kept) for q in THRESHOLDS]
    deficits = [repair_deficit(a, q) for a, q in zip(SHORES, THRESHOLDS)]
    deficit = sum(w*d for w,d in zip(weights, deficits))
    maxima = {False: 0, True: 0}
    for parts, table in tables:
        bill = sum(w*sum(table[a][first_long:]) for a,w in zip(SHORES,weights))
        flag = parts[0] == 2
        maxima[flag] = max(maxima[flag], bill)
    # At m >= 676, at most 3*(1275-676) directed color pairs share a root square.
    square_limit = 3*(1275-676)
    transfers = 2550*maxima[False] + square_limit*max(0, maxima[True]-maxima[False])
    fraction = (Fraction(51*deficit, pairings(52)) + Fraction(transfers, partitions(51))) / scale
    return fraction, (scale, deficit, transfers)


def direct_small():
    """Check the two-sided upper bound by actually exchanging vertices on every K9 layout."""
    from check_conditional import components, matchings, partitions as layouts
    for parts in rooted(5):
        c, d = matchings(parts)
        points = [x for x in range(10) if x != 1]
        actual = 0
        for blocks in layouts(points):
            if len(components((2, *blocks), c)) != 2 or len(components((2, *blocks), d)) != 1:
                continue
            for x, y in combinations(points, 2):
                switched = (1 << x) | (1 << y)
                after = [t ^ switched if (t & switched).bit_count() == 1 else t for t in blocks]
                if len(components((2, *after), c)) == 1 and len(components((2, *after), d)) == 2:
                    actual += 1
        limit = transfer_table(parts)[1][1]
        assert 0 < actual <= limit
        print(f'K9 {parts}: {actual} direct transfers, two-sided upper bound {limit}')


if __name__ == '__main__':
    direct_small()
    tables = [(parts, transfer_table(parts)) for parts in rooted(26)]
    assert len(tables) == 1575
    for first_long, kept in [(3,2), (4,117), (5,243)]:
        upper, entries = price(tables, kept, first_long)
        assert upper < MARGIN, (first_long, kept, upper)
        print(f'K51 from {first_long} triples: at least {kept+1} repairs; maximum bad mass {upper}')
        print('Scale, weighted deficit and transfer charge:', *entries)
