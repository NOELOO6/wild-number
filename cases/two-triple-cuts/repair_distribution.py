"""Recompute the distribution of repairs for a single perfect matching."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, prod


ROOT_MARGINS = {19:94762, 21:1673, 23:160512, 25:80538, 27:4775, 29:147861,
               31:86982, 33:25898, 35:149252, 37:102031, 39:54480, 41:156430,
               43:118344, 45:80259, 47:164786, 49:133204, 51:100958}


@cache
def pairings(sockets):
    return 0 if sockets % 2 else prod(range(1, sockets, 2))


def socket_count(shape):
    return sum(degree * count for degree, count in enumerate(shape))


def shores(shape):
    """The first block of the lowest occupied degree belongs to the left shore."""
    first = next(degree for degree, count in enumerate(shape) if count)
    rest = tuple(count - (degree == first) for degree, count in enumerate(shape))
    for selected in product(*(range(count + 1) for count in rest)):
        left = tuple(k + (d == first) for d, k in enumerate(selected))
        right = tuple(n - k for n, k in zip(shape, left))
        if any(right):
            ways = prod(comb(n, k) for n, k in zip(rest, selected))
            yield left, right, ways


@cache
def connected(shape):
    if socket_count(shape) % 2:
        return 0
    return pairings(socket_count(shape)) - sum(
        ways * connected(left) * pairings(socket_count(right))
        for left, right, ways in shores(shape)
    )


@cache
def opened(shape):
    counts = Counter()
    for degree, count in enumerate(shape):
        if not degree or not count:
            continue
        remainder = list(shape)
        remainder[degree] -= 1
        remainder[degree - 1] += 1
        for bridges, ways in bridge_counts(tuple(remainder)).items():
            counts[bridges] += degree * count * ways
    return counts


@cache
def bridge_counts(shape):
    total = connected(shape)
    if not total:
        return {}
    marked = Counter()
    for left, right, ways in shores(shape):
        for i, x in opened(left).items():
            for j, y in opened(right).items():
                marked[i + j + 1] += ways * x * y
    result = {}
    for bridges, count in marked.items():
        assert count % bridges == 0
        result[bridges] = count // bridges
    zero = total - sum(result.values())
    assert zero >= 0
    if zero:
        result[0] = zero
    return result


def distribution(n, minimum):
    large = 3 + n % 3 if n % 3 else 0
    triples = (n - large) // 3
    result = Counter()
    for a in range(triples + 1):
        b = triples - a
        for extra_left in ([0, large] if large else [0]):
            extra_right = large - extra_left
            if (not extra_left and a < minimum) or (not extra_right and b < minimum):
                continue
            left = [0] * (max(3, large) + 1)
            right = left.copy()
            left[1], left[3], right[3] = 1, a, b
            if large:
                (left if extra_left else right)[large] += 1
            va, vb = 3*a + extra_left, 3*b + extra_right
            for i, x in bridge_counts(tuple(left)).items():
                assert i > 0
                for j, y in bridge_counts(tuple(right)).items():
                    ordinary = va*vb - (2*i - 1)*2*j
                    result[ordinary, ordinary + vb - 2*j] += comb(triples, a)*x*y
    return result


@cache
def worst_cross(smaller):
    triples = smaller // 3
    worst = 0
    for bridges in range(1, 14):
        k = max(8, bridges - 1)
        h = 17 - bridges
        loss = min(2*(triples-u)*(k-8) + 8*comb(u, 2) for u in range(triples+1))
        total = (bridges-1)**2 + min(9*h, h*(h+1))
        worst = max(worst, min(total, k*smaller-loss))
    return worst


def protection():
    high = sum(w for b,w in bridge_counts((0,1,0,17)).items() if b > 13)
    weak = 0
    for a in range(3, 15):
        b = 17-a
        damage = worst_cross(3*min(a,b))
        for i, x in bridge_counts((0,1,0,a)).items():
            for j, y in bridge_counts((0,0,0,b)).items():
                r = 9*a*b - (2*i-1)*2*j
                if r < 338 or r+3*b-2*j < 372 or r < 3*damage+12:
                    weak += comb(17,a)*x*y
    assert (weak, high) == (41661435042159724056545280000, 15869484256103423469748224000)
    assert 51000*(weak+high) < pairings(52)
    return weak, high


def brute(degrees):
    """Enumerate distinct socket pairings, deleting each edge to test connectivity."""
    sockets = tuple(v for v, degree in enumerate(degrees) for _ in range(degree))
    result = Counter()

    def connected_after(edges, skipped):
        seen = {0}
        for _ in range(len(degrees)):
            for e, (u, v) in enumerate(edges):
                if e != skipped and (u in seen or v in seen):
                    seen.update((u, v))
        return len(seen) == len(degrees)

    def visit(remaining, edges):
        if not remaining:
            if connected_after(edges, None):
                bridges = sum(not connected_after(edges, i) for i in range(len(edges)))
                result[bridges] += 1
            return
        for j in range(1, len(remaining)):
            edge = (remaining[0], remaining[j])
            visit(remaining[1:j] + remaining[j+1:], edges + [edge])

    visit(sockets, [])
    return result


if __name__ == "__main__":
    tested = 0
    for blocks in range(1, 5):
        for degrees in combinations_with_replacement(range(6), blocks):
            if sum(degrees) > 10 or sum(degrees) % 2:
                continue
            shape = tuple(degrees.count(d) for d in range(6))
            assert brute(degrees) == bridge_counts(shape), degrees
            tested += 1
    print(f"Direct enumeration agrees on {tested} degree profiles through ten sockets.")
    # Published one-failure sieve, in parts per million except for K15.
    cases = [(15, 2, 20300, 1401400)] + [
        (n, 2, margin, 1000000) for n, margin in ROOT_MARGINS.items()
    ] + [(51, 3, 1, 1000)]
    for n, minimum, num, den in cases:
        dist = distribution(n, minimum)
        population = pairings(n + 1)

        def threshold(index):
            histogram = Counter()
            for key, value in dist.items():
                histogram[key[index]] += value
            cumulative = 0
            for k, count in sorted(histogram.items()):
                cumulative += count
                if n * den * cumulative >= num * population:
                    return k
            raise ValueError("The union bound already excludes every two-component failure.")

        ordinary, total = threshold(0), threshold(1)
        weak = sum(w for (r, s), w in dist.items() if r < ordinary or s < total)
        assert den*n*weak < num*population
        if (n, minimum) == (51, 3):
            assert (ordinary, total, weak) == (338, 372, 36124178328707746090125312000)
        print(n, minimum, ordinary, total, weak)
    print("K51 three-color protection, weak and high-bridge counts:", *protection())
