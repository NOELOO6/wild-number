"""Check the exact incidence and integer estimates for the nine-point root theorem."""

from collections import Counter
from functools import cache
from itertools import combinations
from random import Random

POINTS = frozenset(range(9))
TRIPLES = tuple(map(frozenset, combinations(POINTS, 3)))
FRAMES = tuple((a, b, POINTS-a-b) for a in TRIPLES for b in TRIPLES
               if a.isdisjoint(b) and tuple(sorted(a)) < tuple(sorted(b))
               < tuple(sorted(POINTS-a-b)))
PAIRS = tuple(combinations(POINTS, 2))


@cache
def square_dp(lo, hi, n, total):
    if total < n*lo or total > n*hi:
        return None
    if not n:
        return 0
    return max(d*d+rest for d in range(lo, hi+1)
               if (rest := square_dp(lo, hi, n-1, total-d)) is not None)


def check_table():
    for upper, limit, expected in [(12, 36, 16), (11, 27, 36)]:
        bounds = []
        for b in range(limit+1):
            low = max(0, b-24)
            e = 3*b - 9*low
            m = upper-low
            q, r = divmod(e, m) if m else (0, 0)
            top = 9*low**2 + 2*low*e + q*m*m+r*r
            assert top == square_dp(low, upper, 9, 3*b)
            disjoint = max(0, (4*b*(b-1) - 3*top + 3)//4)
            bounds.append((840-30*b+disjoint+2)//3)
        assert min(bounds) == expected
        print("Upper degree", upper, "minimum", min(bounds), "at",
              [b for b,g in enumerate(bounds) if g == expected])


def check_family(bad):
    b = len(bad)
    degrees = [sum(v in t for t in bad) for v in POINTS]
    codegrees = {(v, w): sum(v in t and w in t for t in bad) for v,w in PAIRS}
    ordered = sum(t.isdisjoint(u) for t in bad for u in bad)
    frames = Counter(sum(t in bad for t in p) for p in FRAMES)
    q2 = sum(d*d for d in codegrees.values())
    d2 = sum(d*d for d in degrees)
    assert ordered == b*b-b-d2+q2
    assert 4*q2 >= d2
    assert sum(i*n for i,n in frames.items()) == 10*b
    assert sum(i*(i-1)*n for i,n in frames.items()) == ordered
    assert 840+ordered <= 30*b+3*frames[0]
    return degrees, frames[0]


def check_inputs():
    assert len(TRIPLES) == 84 and len(FRAMES) == 280
    for t in TRIPLES:
        assert sum(t in f for f in FRAMES) == 10
        for u in TRIPLES:
            if t.isdisjoint(u):
                assert sum(t in f and u in f for f in FRAMES) == 1
    rng = Random(74109)
    for count in (0, 9, 16, 27, 36, 44, 56, 83, 84):
        check_family(set(rng.sample(TRIPLES,count)))
    for ext in (False, True):
        # Each possible root mate independently contributes a partial
        # matching. Omitting the inter-color constraints makes this fuzz
        # test cover a broader family of sparse triple systems.
        best = 280
        for i in range(150):
            bad = set()
            for v in POINTS:
                rest = sorted(POINTS-{v})
                rng.shuffle(rest)
                cap = 3 if ext else 4
                for j in range(cap):
                    bad.add(frozenset((v,rest[2*j],rest[2*j+1])))
            deg, good = check_family(bad)
            assert len(bad) <= 9*cap
            assert all(max(0,len(bad)-24) <= d <= 8+cap for d in deg)
            assert good >= (36 if ext else 16)
            best = min(best,good)
        print("Seeded root-matching samples, exterior edge", ext, "minimum seen", best)
    # A genuine cyclic coloring on nine ordinary vertices, with infinity as root.
    bad = {frozenset((c,(c-i)%9,(c+i)%9)) for c in POINTS for i in range(1,5)}
    print("Cyclic nine-point coloring, distinct triples and clean splits",
          len(bad), check_family(bad)[1])


if __name__ == "__main__":
    check_table()
    check_inputs()
