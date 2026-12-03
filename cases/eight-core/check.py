"""Exact replay of the eight-point split proof at odd orders 23 and 29."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, prod
from pathlib import Path
import os
import subprocess
import sys
import tempfile

from spectrum import spectral_bound

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "two-triple-cuts" / "one-failure"))
from verify import table, domain, incidences, ways, UNIT, ABSORPTION

# Only slopes are inputs. The upper intercepts are recomputed from scratch.
planes = {
    23: [(-3239092, -353709), (-1533302, -427867),
         (-1144765, 0), (-685483, 0)],
    29: [(-2841327, -206183), (-1299125, -242330), (-943577, -366637),
         (-667352, -429029), (-472984, 0), (-322947, 0)],
}


def coarse_bound(executable, n):
    t = (n-8)//3
    hi = comb(n, 2)
    lo = (hi+2)//3
    roots = table(executable, n, n, lo, hi, 8)
    assert len(planes[n]) == t-1
    costs = []
    for j, (x,y) in enumerate(planes[n], 2):
        points = domain(executable, n, j, lo, hi, 8)
        intercept = max(cost-x*h-y*v for h,v,cost in points)
        weight = ways(j)*ways(t-j)*comb(n-3*j, 8)
        costs.append((weight,intercept,x,y))
    bounds = []
    layouts = ways(t)*comb(n,8)
    for m in range(lo,hi+1):
        if m not in roots:
            continue
        good = roots[m][0]*layouts
        for j,(weight,a,x,y) in enumerate(costs,2):
            l,h,v = incidences(n,j,m)
            good -= weight*(a*l+x*h+y*v)
        bounds.append(Fraction(good,layouts*UNIT))
    return min(bounds)


@cache
def matchings(m):
    return 0 if m % 2 else prod(range(1,m,2))


@cache
def connected(t,s):
    """Connected matchings after contracting t triples and s singletons."""
    if t == 0:
        return int(s == 2)
    total = matchings(3*t+s)
    for i,j in product(range(1,t+1),range(s+1)):
        if (i,j) != (t,s):
            total -= (comb(t-1,i-1)*comb(s,j)*connected(i,j)
                      * matchings(3*(t-i)+s-j))
    assert total >= 0
    return total


@cache
def profiles(t,c,r):
    """Distinguish free triples, core vertices, and the root."""
    if t+c+r == 0:
        return {():1}
    a,b,d = (1,0,0) if t else (0,1,0) if c else (0,0,1)
    counts = Counter()
    for i,j,k in product(range(a,t+1),range(b,c+1),range(d,r+1)):
        factor = comb(t-a,i-a)*comb(c-b,j-b)*comb(r-d,k-d)*connected(i,j+k)
        if factor:
            for tail,number in profiles(t-i,c-j,r-k).items():
                counts[tuple(sorted(((i,j,k),)+tail))] += factor*number
    assert sum(counts.values()) == matchings(3*t+c+r)
    return counts


def moments(n):
    # Units of 1/560. A 3-subset receives 5 units, a 4-subset 4 units.
    cc, cr = (7,8) if n == 23 else (6,6)
    raw = first = second = 0
    for components, mass in profiles((n-8)//3,8,1).items():
        blocked = 0
        if all(j for _,j,_ in components):
            polynomial = Counter({0:1})
            for _,j,_ in components:
                polynomial.update({s+j:v for s,v in polynomial.items()})
            blocked = 5*polynomial[3] + 4*polynomial[4]
        score = blocked - cc*components.count((0,2,0)) - cr*components.count((0,1,1))
        raw += mass*blocked
        first += mass*score
        second += mass*score**2
    M = matchings(n+1)
    assert (raw-first)*n == (28*cc+8*cr)*M
    return Fraction(n*raw,560*M), Fraction(second*M-first**2, (560*M)**2)


def check(exe,n):
    lower = coarse_bound(exe,n)
    rho = spectral_bound((n+1)//2)
    mean, single = moments(n)
    assert mean < 1 and single >= 0
    variance = n*(1+(n-1)*rho)*single
    upper = variance / (variance+(1-mean)**2)
    assert upper < lower
    print(f'K{n}: coarse probability >= {lower}, rho = {rho}')
    print(f'mean = {mean}, marginal variance = {single}, tail <= {upper}')
    print(f'at least {(lower-upper)*10**6//1} splittable exteriors per million')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    with tempfile.TemporaryDirectory() as temp:
        exe = str(Path(temp)/'avoidance')
        subprocess.run([os.environ.get('CXX','c++'), '-std=c++17','-O2',
                        '-fsanitize=undefined','-fno-sanitize-recover=all',
                        str(ABSORPTION/'avoidance.cpp'),'-o',exe],check=True)
        for n in (23,29):
            check(exe,n)
