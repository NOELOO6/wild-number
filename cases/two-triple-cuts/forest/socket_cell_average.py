"""Average the outside-cell avoidance estimate over random matching edges."""
from bisect import bisect_left
from fractions import Fraction
from functools import cache
from math import ceil, comb
from cut_transfer import partitions

SCALE = 10**9


class AvoidanceHull:
    """A decreasing concave upper bound for the tabulated probabilities."""

    def __init__(self, table):
        points = []
        largest = 0
        for x, value in sorted(table, reverse=True):
            largest = max(value, largest)
            points.append((x, largest))
        hull = []
        for x, y in reversed(points):
            while len(hull) >= 2:
                a, b = hull[-2]
                c, d = hull[-1]
                if (d-b)*(x-c) > (y-d)*(c-a):
                    break
                hull.pop()
            hull.append((x, y))
        if not hull:
            raise ValueError("empty avoidance table")
        self.points = hull
        self.xs = [x for x, y in hull]

    def at(self, lower_mean):
        if lower_mean <= self.xs[0]:
            return self.points[0][1]
        if lower_mean >= self.xs[-1]:
            return self.points[-1][1]
        j = bisect_left(self.xs, lower_mean)
        a, b = self.points[j-1]
        c, d = self.points[j]
        return ((c-lower_mean)*b+(lower_mean-a)*d)/(c-a)


@cache
def raw_complement_bound(excluded, free, drawn, root_mate):
    """Upper-bound mean raw labels wholly in the omitted points.

    The omitted set consists of the excluded points and the drawn complete pairs.
    The remaining mandatory points can only prevent a label from being omitted.
    """
    e=excluded
    def selected(j):
        if j>free or j>drawn:
            return Fraction(0)
        return Fraction(comb(drawn,j),comb(free,j))
    p1,p2,p3=map(selected,(1,2,3))
    low=max(0,1275-75*(51-e)+3*comb(51-e,2)-(51-e)*max(0,(50-e)//2))
    high=min(e*max(0,(e-1)//2),1275-75*(51-e)+3*comb(51-e,2))
    def charge(three):
        two=3*comb(e,2)-3*three
        one=75*e-2*two-3*three
        zero=1275-one-two-three
        baseline=three+two*p1+one*p2+zero*p3
        # Each free matching edge lies in exactly three rooted labels.
        # If the root mate is mandatory, its own label is certainly retained.
        if root_mate:
            return baseline-free*p3+2*free*max(p1-p2,p2-p3)
        return baseline+3*free*max(p1-p2,p2-p3)
    return max(charge(low),charge(high))


@cache
def expected_root_count(min_roots, free, drawn, mandatory, root_mate, labels=0, beta=0):
    """Lower-bound the average number of distinct rooted triples in the outside cell."""
    q=mandatory+2*(free-drawn)
    excluded=51-mandatory-2*free
    eligible=51-excluded
    raw_min=max(0,1275-75*excluded+3*comb(excluded,2)
                -excluded*max(0,(excluded-1)//2),eligible*max(0,eligible-26))
    eligible_roots=max(0,(raw_min+2)//3,raw_min-1275+min_roots)
    if labels:
        # The generic color is uniform among the 45+f colors at one rooted triple.
        generic=45+labels
        eligible_roots=max(eligible_roots,
            Fraction((min_roots-216-labels)*(generic-3*(2+beta)),generic))

    def survives(j):
        j=min(j, free)
        return Fraction(comb(free-j,drawn),comb(free,drawn))

    mean=eligible_roots*survives(3)
    if free>=3:
        degree=max(0,25-excluded,75-3*excluded-(1275-min_roots))
        incidences=mandatory*degree
        if root_mate:
            if not mandatory:
                raise ArithmeticError("the required root mate has no mandatory socket")
            incidences+=max(0,free-degree)
            mean+=free*(survives(1)-survives(2))
        mean+=incidences*(survives(2)-survives(3))
    outside=51-q
    raw_omitted=min(outside*max(0,(outside-1)//2),
                    raw_complement_bound(excluded,free,drawn,root_mate))
    raw_remaining=max(q*max(0,q-26),1275-75*outside+3*comb(outside,2)-raw_omitted)
    # Excess rooted labels that meet the omitted points cannot reduce the
    # number of distinct rooted triples inside q. Each excess triple outside
    # the mandatory set is omitted somewhere with probability >=drawn/free.
    excess=1275-min_roots
    excess_in_mandatory=min(2*comb(mandatory,3),2*(mandatory*max(0,(mandatory-1)//2))//3)
    rescued=Fraction(drawn,free)*max(0,excess-excess_in_mandatory) if free else 0
    mean=max(mean,raw_remaining-excess+rescued,Fraction(raw_remaining,3))
    return mean


def conditional_outside_prices(min_roots, cap, by_count):
    hulls = {q: AvoidanceHull([(v, min(y, cap(5,q))) for v, y in points])
             for q, points in by_count.items()}

    @cache
    def expected(p, q, free, drawn, mandatory, root_mate, labels=0, beta=0):
        """Bound an attachment price with p points in the one-socket cell."""
        if p<1 or (p-1)%3 or q<5 or (q-5)%3 or not 0<=drawn<=free:
            raise ArithmeticError("invalid exterior shore")
        if q!=mandatory+2*(free-drawn):
            raise ArithmeticError("exterior cell has inconsistent size")
        mean=expected_root_count(min_roots,free,drawn,mandatory,root_mate,labels,beta)
        probability=cap(1,p)*hulls[q].at(mean)
        layouts=p*comb(q,5)*partitions(p-1)*partitions(q-5)
        return ceil(SCALE*layouts*probability)

    return expected
