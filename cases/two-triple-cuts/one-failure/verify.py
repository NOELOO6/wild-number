"""Check the two-region bounds for root-cut-free layouts with at most one failed color."""
from functools import cache
from math import comb, factorial
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ABSORPTION = HERE.parents[1] / "absorption"
sys.path.insert(0, str(ABSORPTION))
from small_components import distinct_interval

UNIT = 10**8


@cache
def ways(t):
    return factorial(3*t) // (6**t * factorial(t))


@cache
def table(executable, n, q, lo, hi, reserved=0):
    lines = subprocess.check_output(
        [executable, str(n), "1", str(q), "--design", str(lo), str(hi), str(reserved)], text=True)
    rows = {}
    for line in lines.splitlines():
        v, lower, upper = map(int, line.split())
        if lower <= upper:
            rows[v] = (lower, upper)
    return rows


def choose(a, b):
    return comb(a, b) if 0 <= b <= a else 0


def incidences(n, j, m):
    """Closed supports and their total inside and outside distinct-triple counts."""
    k, b, root, w = n//2, 3*j//2, j%2, comb(n, 2)
    inside = outside = 0
    for r, i, number in ((0, 0, (n-6)*m+w), (0, 1, 3*m-w),
                         (1, 0, 3*m-w), (1, 1, w)):
        used = 3-r-i
        if not r or root:
            inside += number * choose(k-used, b-used)
        if not r or not root:
            outside += number * choose(k-used, b)
    return n*comb(k, b), inside, outside


def domain(executable, n, j, lo, hi, reserved=0):
    s, q, w = 3*j, n-3*j, comb(n, 2)
    total = w - s*3*(n-1)//2 + 3*comb(s, 2)
    h0 = distinct_interval(n, 1, n, w, lo, s)[0]
    h1 = distinct_interval(n, 1, n, w, hi, s)[1]
    v0 = distinct_interval(n, 1, n, w, lo, q)[0]
    v1 = distinct_interval(n, 1, n, w, hi, q)[1]
    if j % 2:
        h0 = max(h0, s//2)
    if j == 2:
        h1 = min(h1, 12)
    small = table(executable, n, s, lo, hi)
    large = table(executable, n, q, lo, hi, reserved)
    points = []
    for h in range(h0, h1+1):
        if h not in small:
            continue
        for v in range(max(v0, total-(w-lo)-h), min(v1, total-h)+1):
            if v in large:
                cost = (small[h][1]*large[v][1] + UNIT-1)//UNIT
                points.append((h, v, cost))
    if not points:
        raise ValueError("empty support table")
    return points


def lower_bounds(executable, n, lo, hi, planes):
    reserved = 0 if n%3 == 0 else 3+n%3
    t = (n-reserved)//3
    last = t if reserved else t//2
    if len(planes) != last-1:
        raise ValueError("missing component size")
    charges = [0, 0]
    for j, (x, y) in enumerate(planes, start=2):
        points = domain(executable, n, j, lo, hi, reserved)
        intercept = max(cost-x*h-y*v for h, v, cost in points)
        for m in (0, 1):
            labels, inner, outer = incidences(n, j, m)
            charges[m] += ways(j)*ways(t-j)*comb(n-3*j, reserved)*(labels*intercept+x*inner+y*outer)
    roots = table(executable, n, n, lo, hi, reserved)
    layouts = ways(t)*comb(n, reserved)
    result = []
    for m in range(lo, hi+1):
        if m not in roots:
            continue
        numerator = 2*layouts*roots[m][0]-charges[0]-m*(charges[1]-charges[0])
        result.append((numerator*10**6//(2*layouts*UNIT), m))
    return result


def check(n, executable, rules):
    first = (comb(n, 2)+2)//3
    bounds = []
    for lo, hi, planes in rules["bands"]:
        if lo != first or not lo <= hi <= comb(n, 2):
            raise ValueError("gap in the distinct-triple counts")
        bounds.extend(lower_bounds(executable, n, lo, hi, planes))
        first = hi+1
    if first != comb(n, 2)+1 or min(bounds)[0] < rules["ppm"]:
        raise ValueError("threshold not certified")
    print(f"K{n}: {min(bounds)[0]} per million, worst m={min(bounds)[1]}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    rules = json.loads((HERE/"prices.json").read_text())
    parser.add_argument("orders", type=int, nargs="*", default=sorted(map(int, rules)))
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"avoidance")
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2", "-Wall", "-Wextra",
                        "-fsanitize=undefined", "-fno-sanitize-recover=all",
                        str(ABSORPTION/"avoidance.cpp"), "-o", exe], check=True)
        for n in parser.parse_args().orders:
            check(n, exe, rules[str(n)])
