"""Replay the completion bounds using exact subset probabilities."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def matchings(edges):
    for length in range(len(edges) + 1):
        for pairs in combinations(edges, length):
            if len({v for edge in pairs for v in edge}) == 2 * length:
                yield pairs


def rate(m, home, cross, seeds, a, b, c):
    r = m % 3
    # The root belongs to a closed augmented side exactly in odd parity.
    within = seeds | ({r} if (a + len(seeds)) % 2 else set())
    left = seeds
    right = {v + r for v in seeds}
    if any((x in within) != (y in within) for x, y in home):
        return 0
    if any((x in left) != (y in right) for x, y in cross):
        return 0
    force_a = len(within - {v for e in home for v in e})
    force_b = len(right - {y for x, y in cross})
    force_c = len(left - {x for x, y in cross})
    if (a - force_a) % 2 or b - force_b != c - force_c:
        return 0
    counts = (choose((m + 1) // 2 - r - 1 + len(home), (a - force_a) // 2)
              * choose(m - 2 * r + len(cross), b - force_b))
    return Fraction(counts, comb(m - r, a) * comb(m - r, b) * comb(m - r, c))


def test(m, ppm, prices):
    k, r = divmod(m, 3)
    internal = list(combinations(range(r + 1), 2))
    across = list(product(range(r), range(r, 2 * r)))
    seeds = [set(s) for n in range(r + 1) for s in combinations(range(r), n)]
    if len(prices) != 1 + len(internal) + len(across):
        raise ValueError("incorrect price dimension")
    for home, cross in product(matchings(internal), matchings(across)):
        if any(rate(m, home, cross, s, 0, 0, 0) for s in seeds if s):
            continue
        loss = 0
        for u, v, w in product(range(k + 1), repeat=3):
            for s in seeds:
                if not 1 <= u + v + w + len(s) <= m // 2:
                    continue
                p = rate(m, home, cross, s, 2 * u + w, 2 * v + u, 2 * w + v)
                loss += comb(k, u) * comb(k, v) * comb(k, w) * p
        used = [e in home for e in internal] + [e in cross for e in across]
        bill = prices[0] + sum(p for p, active in zip(prices[1:], used) if active)
        if 10**6 * loss > bill:
            raise ArithmeticError((m, home, cross))
    if ppm + 3 * (m * prices[0] + sum(prices[1:])) > 10**6:
        raise ArithmeticError((m, ppm))
    print(f"K{3*m}: at least {ppm:,} per million completions")


if __name__ == "__main__":
    data = re.findall(r"⟨(\d+),(\d+),\[([-\d,]+)\]⟩",
                      (HERE / "TeamPrices.lean").read_text())
    if [int(m) for m, _, _ in data] != list(range(5, 26, 2)):
        raise ValueError("incomplete rule table")
    for m, ppm, prices in data:
        test(int(m), int(ppm), list(map(int, prices.split(","))))
