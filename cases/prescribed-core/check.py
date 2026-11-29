"""Exact lower bounds for a prescribed set of four, five or six terminals."""
from fractions import Fraction as F
from functools import cache
from math import comb, factorial
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
# This checker has the same filename as the existing matching recurrence.
from importlib.util import module_from_spec, spec_from_file_location

spec = spec_from_file_location("piece_moments", HERE.parent / "one-extra/piece-moments/check.py")
moments = module_from_spec(spec)
spec.loader.exec_module(moments)
TARGET = F(1, 100)


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@cache
def partitions(t):
    return factorial(3*t) // (6**t * factorial(t))


def plant(q, h):
    return F(partitions(q//3-h), partitions(q//3)) if 0 <= 3*h <= q else F(0)


def raw_lower(N, q):
    k, remainder = divmod(choose(q, 2), N-1)
    return (N-1)*choose(k, 3) + remainder*choose(k, 2)


def raw_upper(N, q):
    """Concentrate the internal edge counts with their fixed sum and range."""
    lo, hi = max(0, q-N//2), q//2
    if lo == hi:
        return (N-1)*choose(lo, 3)
    full, extra = divmod(choose(q, 2)-(N-1)*lo, hi-lo)
    return full*choose(hi, 3) + (N-2-full)*choose(lo, 3) + choose(lo+extra, 3)


def conditional_neighbors(N, q):
    if q < 3:
        return F(0)
    incident = min(choose(q, 3), q+3*((q-1)//2))
    return 10*plant(q, 2)*raw_upper(N, q) + 2*plant(q, 1)*incident


def histograms(colors, edge_sum, k, last):
    if k == last:
        if edge_sum == colors*k:
            yield {k: colors}
        return
    for count in range(colors+1):
        rest = colors-count
        ends = edge_sum-k*count
        if rest*(k+1) <= ends <= rest*last:
            for tail in histograms(rest, ends, k+1, last):
                yield {k: count, **tail}


# Integer prices of an endpoint common to the two partial matchings.
PRICES = {(26, 4): (-796, -236, -1168, 17797, 0),
          (26, 5): (-796, -236, -1168, 2406, 0),
          (32, 4): (-3660, -10585, -33510, 296535, 0),
          (32, 5): (-3660, -10585, -33510, 229243, 0)}


def read_census(binary, q):
    rows = subprocess.check_output([str(binary), str(q)], text=True).splitlines()
    return [tuple(map(int, row.split())) for row in rows]


def conditional_hit(N, doubles, rows):
    """Lower affine bound on finding a six-set after planting the last triple."""
    q = N-8
    first, last = q-N//2, q//2
    price = dict(zip(range(first, last+1), PRICES[N, doubles], strict=True))
    caps = {}
    for a, b, common, value in rows:
        if a in price and b in price:
            key = (a, b)
            adjusted = value - (price[a]+price[b])*common
            caps[key] = max(caps.get(key, adjusted), adjusted)
    factor = plant(q, 3)/choose(q-9, 3)
    lb = None
    for hist in histograms(N-1, choose(q, 2), first, last):
        # Every double retains at least K-1 pairs. The planting color retains
        # a perfect matching. A color originally missing the five-set has
        # only K free pairs, so cannot retain last=K+1.
        K = (N-10)//2
        if not 1 <= hist[last] <= 10-doubles or sum(hist[k] for k in range(K-1, last+1)) < doubles:
            continue
        raw = sum(v*choose(k, 3) for k, v in hist.items())
        same = sum(v*choose(k, 3)*choose(k-3, 3) for k, v in hist.items())
        bill = sum(v*w*caps[a,b] for a, v in hist.items() for b, w in hist.items())
        bill -= sum(v*caps[k,k] for k, v in hist.items())
        bill += sum(4*v*k*(q-2)*price[k] for k, v in hist.items())
        second = 100*plant(q, 4)*same + factor*bill
        value = 10*plant(q, 2)*raw - second/2
        lb = value if lb is None else min(lb, value)
    assert lb is not None
    return lb, 10*plant(q, 2)


@cache
def connected_fraction(j):
    return F(moments.connected(j, (), True), moments.completions(0, j))


def support_mass(k, t, j):
    return F(choose(k, 3*j//2)*partitions(j)*partitions(t-j), partitions(t))


def short_range(N, s, doubles, census):
    q, t = N-s, (N-s)//3
    inside = choose(s, 2)
    counts = [N-1-inside+doubles, inside-2*doubles, doubles]
    k = (N-2*s)//2
    labels = sum(v*choose(k+i, 3) for i, v in enumerate(counts))
    tail = sum(connected_fraction(j)*sum(v*support_mass(k+i, t, j) for i, v in enumerate(counts))
               for j in range(4, t+1, 2))
    second_min = raw_lower(N, q-6)
    scale = 100*plant(q, 4)/(2+conditional_neighbors(N, q-12))
    gain = scale*labels*second_min
    loss = scale*min(labels+second_min, 2*raw_upper(N, q-6))
    # Deleting D extra labels loses at most two orders of D neighboring label lists.
    last_cost = F(0)
    hit, slope = F(0), F(0)
    if (N, doubles) in PRICES or (N, doubles) == (38, 5):
        j = t-1
        last_cost = sum(v*support_mass(k+i, t, j) for i, v in enumerate(counts))
        tail -= connected_fraction(j)*last_cost
        if (N, doubles) in PRICES:
            hit, slope = conditional_hit(N, doubles, census[q-3])
        else:
            den = 1 + conditional_neighbors(N, q-9)
            slope = 10*plant(q-3, 2)/den
            hit = slope*raw_lower(N, q-3)
    points = {F(0), F(labels)}
    if loss:
        points.add(min(F(labels), gain/loss))
    if slope:
        points.add(min(F(labels), max(F(0), hit/slope)))
    return min(1-tail-10*plant(q, 2)*(labels-d) + max(0, gain-loss*d)
               - last_cost*(1-max(0, hit-slope*d)) for d in points)


def middle_range(N, s):
    # Convexity in the number of internal edges maximizes every support
    # count when as many colors as permitted have two internal edges.
    t, e = (N-s)//3, choose(s, 2)
    doubles = 0 if s == 4 else e//2
    k = (N-2*s)//2
    counts = [N-1-e+doubles, e-2*doubles, doubles]
    return 1-sum(v*support_mass(k+b, t, j) for b, v in enumerate(counts) if v
                 for j in range(2, t+1, 2))


def check():
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory)/"partial-pairs"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O2",
                        "-fsanitize=undefined", "-fno-sanitize-recover=all",
                        str(HERE/"partial_pairs.cpp"), "-o", str(binary)], check=True)
        census = {q: read_census(binary, q) for q in (18, 24)}
    worst = (F(1), 0)
    for N in range(16, 3*300+6, 2):
        s = 4+(N-4)%3
        if (N-s)//3 >= 300:
            continue
        if N < 68:
            limits = [0] if s == 4 else range(choose(s, 2)//2+1)
            bound = min(short_range(N, s, d, census) for d in limits)
            print(f"K{N}, {s} terminals: {int(1000000*bound)} per million")
        else:
            bound = middle_range(N, s)
        assert bound >= TARGET, (N, s, bound)
        worst = min(worst, (bound, N))
    # These are the uniform bounds in the large-t argument of the proof.
    assert F(3017,1000)*F(5,2)/F(2983,1000)**2 < F(86,100)
    assert F(86,100)*(1+F(22,300)) < 1-TARGET
    assert F(86,100)*(1+F(10,300))+F(37,2*300) < 1-TARGET
    print("Verified the finite range. Minimum per million:", int(worst[0]*1000000), "at", worst[1])


if __name__ == "__main__":
    check()
