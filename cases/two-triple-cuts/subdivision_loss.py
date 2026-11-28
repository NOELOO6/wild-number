"""Joint first, pair and triple estimates using the same forbidden subdivisions."""
from fractions import Fraction as F
from math import comb
from typing import NamedTuple

from singleton_cuts import partitions


class Line(NamedTuple):
    constant: F
    slope: F = F(0)

    def at(self, x):
        return self.constant+self.slope*x


def presence(first, second, x, overlap=False):
    """A linear minorant, using the integer chord that is best at x."""
    a, b = first.at(x), second.at(x)
    if a <= 0:
        return Line(0)
    y = max(0, b//a) + int(overlap)
    coefficient = 2*y + (1 if overlap else 2)
    divisor = (y+1)*(y+2)
    result = Line((coefficient*first.constant-second.constant)/divisor,
                  (coefficient*first.slope-second.slope)/divisor)
    return result if result.at(x) > 0 else Line(0)


def outside_probabilities(n, j, size, inside_hits, distinct_low):
    """Bounds when the whole specified set avoids a random component support."""
    k, a = (n-1)//2, j % 2
    b = (3*j-a)//2

    def p(i):
        return F(comb(k-b, i), comb(k, i))

    degree = size//2 if a else (size+1)//2
    incidences = comb(size, 2)+(1-a)*size
    eligible = incidences-a*size*((size-1)//2)
    if size == 6:
        eligible = max(eligible, incidences-a*min(12, F(3*inside_hits, distinct_low)))
    base = F(n-a*size, n)*p(size)
    return (base+max(0, eligible)*(p(size-1)-p(size))/n,
            base+F(incidences, n*degree)*(p(size-degree)-p(size)))


class Exterior:
    def __init__(self, n, j, sides, bounds, low, high, missing, hits, disjoint,
                 peer_pairs, pair_high):
        q, r = n-3*j, n//3-j
        mass, local_low, local_high, hit_cap, p, floor, conditional, _, _ = sides
        self.mass, self.p = mass, p
        lo6, self.hi6 = outside_probabilities(n, j, 6, hits, low)
        hi9 = outside_probabilities(n, j, 9, hits, low)[1]
        hi12 = outside_probabilities(n, j, 12, hits, low)[1]
        count = max((local_low+4)//5, local_low-missing, low*lo6)
        self.hit_cap = F(hit_cap, 10)
        outside = bounds[q-6]
        mean = min(outside.vmax, hi9*disjoint/count)
        avoid = max(floor, outside.lower_intercept+outside.lower_slope*mean)
        self.first = ((count*floor, floor), (count*avoid, outside.max_lower))
        dis = F(100*partitions(r-4), partitions(r))*pair_high*hi12*bounds[q-12].top
        shared = F(partitions(r-3), partitions(r))*peer_pairs*hi9*bounds[q-9].top
        self.second = Line(min(p*min(high, local_high)*conditional, dis+shared))

    def saving(self, x):
        bad = min((Line(self.hit_cap), Line(0, self.hi6)), key=lambda z: z.at(x))
        first = max((Line(self.p*(v-u*bad.constant), -self.p*u*bad.slope)
                     for v, u in self.first), key=lambda z: z.at(x))
        return presence(first, self.second, x)


def certify(n, target, base, cost, labels, H, disjoint, left, right, count,
            max_neighbors, most_pairs, lower_avoid, B, p1, p2, bounds, extra):
    """Certify this whole distinct-six interval, including every possible inside loss."""
    missing = labels-left
    f_low = F(max(F(H, 5), H-9*missing), 20)
    f_high = min(right, F(H, 10))
    if f_low > f_high:
        return True, target
    pair, six = bounds[n-12], bounds[n-6]
    min_neighbors = max((extra.sl+4)//5, extra.sl-missing)
    min_third = max((extra.rl+4)//5, extra.rl-missing)
    choices = min_neighbors*min_third
    reduction = max(choices, 3*choices-3*f_high*extra.rh)
    second = Line(B, -p2*extra.third_probability*bounds[n-18].bottom*reduction)
    pairs = (Line(0),
             Line(p2*count*pair.bottom, -2*p2*max_neighbors*pair.bottom),
             Line(p2*count*lower_avoid, -2*p2*max_neighbors*pair.max_lower))

    # Count incidences of root triples outside one distinct six.
    disjoint_high = min(right*six.vmax, disjoint-(labels-right)*six.vmin)
    peer_pairs = min(extra.peer_pairs, (20*right-20*f_low)*(extra.peer_count-1))
    sides = [Exterior(n, j, side, bounds, left, right, missing, H,
                      disjoint_high, peer_pairs, most_pairs)
             for j, side in enumerate(extra.long_sides, start=3)]
    least = 1
    stack = [(f_low, f_high, 0)]
    while stack:
        lo, hi, depth = stack.pop()
        x = (lo+hi)/2
        first = max(pairs, key=lambda z: z.at(x))
        cr = presence(first, second, x, overlap=True)
        slope = p1*six.bottom+cr.slope
        constant = base-cost+cr.constant
        for side in sides:
            line = side.saving(x)
            constant += side.mass*line.constant
            slope += side.mass*line.slope
        margin = constant+slope*(lo if slope >= 0 else hi)
        assert isinstance(margin, F)
        if margin >= target:
            least = min(least, margin)
        elif depth < 4 and lo < hi:
            stack.extend(((lo, x, depth+1), (x, hi, depth+1)))
        else:
            return False, margin
    return True, least
