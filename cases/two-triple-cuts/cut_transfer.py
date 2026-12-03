"""Count ordinary swaps that destroy a specified cut and create a cut in another matching."""
from collections import Counter
from functools import cache
from itertools import product
from math import comb, factorial, prod


@cache
def cycles(length):
    """Count labelled cyclic bit strings by ones, adjacent 11s and the first two bits."""
    tally = Counter()
    for first, second in product(range(2), repeat=2):
        states = {(first + second, first * second, second): 1}
        for _ in range(2, length):
            nxt = Counter()
            for (s, h, prev), val in states.items():
                for bit in range(2):
                    nxt[s + bit, h + prev * bit, bit] += val
            states = nxt
        for (s, h, last), val in states.items():
            tally[s, h + last * first, first, second] += val
    return tally


def first_supports(parts):
    tally = cycles(parts[0])
    for k in parts[1:]:
        free = Counter()
        for (s, h, _, _), count in cycles(k).items():
            free[s, h] += count
        nxt = Counter()
        for (s, h, first, second), count in tally.items():
            for (t, j), val in free.items():
                nxt[s + t, h + j, first, second] += count * val
        tally = nxt
    return tally


@cache
def partitions(n):
    if n < 0 or n % 3:
        return 0
    return factorial(n) // (6 ** (n // 3) * factorial(n // 3))


@cache
def changed_cuts(n, a, b, intersection):
    """Number of (old triple partition, unordered swap) for two fixed supports."""
    i = intersection
    outer = n - a - b + i

    def refine(j):
        return prod(map(partitions, (j, a-j, b-j, n-a-b+j)))

    return i * outer * refine(i-1) + (a-i) * (b-i) * refine(i+1)


def transfer(parts, min_first=1, max_first=None, min_second=1, max_second=None):
    """Lengths count matching edges of each color; first part contains the singleton."""
    if not parts or min(parts) < 2:
        raise ValueError("two disjoint matchings require alternating cycles of length at least four")
    p = sum(parts)
    n = 2 * p - 1
    if n % 3:
        raise ValueError("ordinary points must partition into triples")
    t = n // 3
    max_first = t//2 if max_first is None else max_first
    max_second = t//2 if max_second is None else max_second
    total = Counter()
    for (s, h, alpha, neighbor), multiplicity in first_supports(parts).items():
        a = 2*s-alpha
        if a % 3 or not 3*min_first <= a <= 3*max_first:
            continue
        root_type = alpha + neighbor
        inner = h - (root_type == 2)
        cross = 2*(s-h) - (root_type == 1)
        outside = p - 2*s+h - (root_type == 0)
        for j in range(min_second, max_second+1):
            b = 3*j
            beta = j % 2
            draw = (b-beta)//2
            for x in range(min(draw, inner)+1):
                for y in range(max(0, draw-x-outside), min(draw-x, cross)+1):
                    i = 2*x+y+beta*neighbor
                    layouts = changed_cuts(n,a,b,i)
                    total[a//3,j] += (multiplicity * comb(inner,x) * comb(cross,y)
                                      * comb(outside,draw-x-y) * layouts)
    return total


def unrooted(total, low=2):
    if total == 0:
        yield ()
    for k in range(low, total+1):
        for suffix in unrooted(total-k, k):
            yield (k, *suffix)


def rooted(total):
    for k in range(2, total+1):
        for suffix in unrooted(total-k):
            yield (k, *suffix)


def verify_51():
    from fractions import Fraction
    from repair_distribution import distribution, pairings
    ways = partitions(51)
    maxima = [0] * 9
    worst = 0
    total = 0
    for parts in rooted(26):
        cells = transfer(parts, 3)
        cost = sum(cells.values())
        if cost > worst:
            worst, form = cost, parts
        for a in range(3, 9):
            maxima[a] = max(maxima[a], sum(cells[a,b] for b in range(1,9)))
        total += 1
    assert total == 1575
    print(f"{total} rooted cycle types, worst {form}, cut-transfer cost {worst}/{ways}")
    assert 25 * worst < ways
    d = distribution(51,3)
    pair = pairings(52)
    long = sum(d.values())
    gain = sum(value * ways for (value,_),ways in d.items())
    lower = (Fraction(gain, pair) - 50*Fraction(worst, ways)) / Fraction(long,pair)
    print(f"Conditional mean at least {lower} ({float(lower):.8f})")
    print("Maximum charges by shorter side", maxima)
    assert lower > 196


def verify_smaller_orders():
    from fractions import Fraction
    from repair_distribution import bridge_counts, pairings
    for n, m, expected, guarantee in (
        (33, 4, 28185821957610240000, 1),
        (39, 6, 4265611875010496102400000, 63),
        (45, 7, 1380523610006120005730304000000, 157),
    ):
        p = (n+1)//2
        types = list(rooted(p))
        worst = max(sum(transfer(row, m, m).values()) for row in types)
        assert worst == expected
        t = n//3
        a = m if m%2 else t-m
        b = t-a
        count = gain = 0
        for i, x in bridge_counts((0,1,0,a)).items():
            for j, y in bridge_counts((0,0,0,b)).items():
                weight = comb(t,a)*x*y
                count += weight
                gain += weight*(9*a*b-(2*i-1)*2*j)
        lower = (gain-Fraction((n-1)*worst*pairings(n+1),partitions(n)))/count
        assert lower > guarantee-1
        print(f"K{n}, {len(types)} types, {m} triples, {guarantee} clean repairs, bound {lower}")


if __name__ == "__main__":
    verify_51()
    verify_smaller_orders()
