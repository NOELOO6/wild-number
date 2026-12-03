"""Directed shared-pair charges for two matchings on an open nine-point frame."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial, prod

from cut_transfer import partitions
from joint_transfers import supports


@cache
def pairings(n):
    return 0 if n % 2 else prod(range(1, n, 2))


def multiply(first, second):
    result = [0]*(len(first) + len(second) - 1)
    for i, a in enumerate(first):
        if a:
            for j, b in enumerate(second):
                result[i+j] += a*b
    return result


@cache
def typed_pairings(p, q, root):
    """Coefficient k counts perfect matchings with k cross edges, except the root edge.

    The optional root is paired to a point of type 0 or 1 as specified.
    """
    if root >= 0:
        available = (p,q)[root]
        if not available:
            return (0,)
        return tuple(available*x for x in typed_pairings(p-(root==0), q-(root==1), -1))
    return tuple(comb(p,k)*comb(q,k)*factorial(k)*pairings(p-k)*pairings(q-k)
                 for k in range(min(p,q)+1))


@cache
def attached(h, g, p, q, root):
    """All p+q ordinary triples and the possible root attach to the same hub."""
    values = list(typed_pairings(h+3*p, g+3*q, root))
    for a in range(p+1):
        for b in range(q+1):
            for inside in ([-1,root] if root >= 0 else [-1]):
                if (a,b,inside)==(p,q,root):
                    continue
                outer_root = root if inside == -1 else -1
                remainder = typed_pairings(3*(p-a), 3*(q-b), outer_root)
                contribution = multiply(attached(h,g,a,b,inside), remainder)
                ways = comb(p,a)*comb(q,b)
                for k, count in enumerate(contribution):
                    if count:
                        values[k] -= ways*count
    if min(values) < 0:
        raise ArithmeticError("negative matching count")
    return tuple(values)


def directed(parts, cap=lambda _h,_q: Fraction(1)):
    """Count frames with c's closed support and d's connected split shores.

    The returned keys are the two ordinary-point shore sizes, their
    intersection size, membership of d(root) in c's shore and membership
    of c(root) in d's shore.
    """
    half = sum(parts)
    n = 2*half-1
    if n % 3 or n < 9 or min(parts)<2:
        raise ValueError("expected a rooted alternating-cycle type")

    @cache
    def shore(v,w,h,g,root,cross):
        a,b = v-h,w-g
        if min(a,b)<0 or a%3 or b%3:
            return Fraction(0)
        total = typed_pairings(v,w,root)
        if cross>=len(total) or not total[cross]:
            return Fraction(0)
        p = Fraction(attached(h,g,a//3,b//3,root)[cross],total[cross])
        # The two cells are independently partitioned, before requiring the
        # matching to attach to the hub.
        p = min(p,cap(h,v)*cap(g,w))
        return p*comb(v,h)*comb(w,g)*partitions(a)*partitions(b)

    tally=Counter()
    for (s,both,alpha,mate,last), multiplicity in supports(parts).items():
        a=2*s-alpha
        if a%3 or not 3<=a<=n-6:
            continue
        # Each d edge other than its root edge sees zero, one, or two
        # endpoints in c's shore. Distinguish the edge through c(root).
        inner=both-(alpha+mate==2)
        cross=2*(s-both)-(alpha+mate==1)
        outer=half-2*s+both-(alpha+mate==0)
        sizes=(outer,cross,inner)
        special=alpha+last
        for b in range(3,n-5,3):
            beta=b%2
            take=(b-beta)//2
            root_type=0 if mate else 1
            for x in range(min(take,inner)+1):
                for y in range(max(0,take-x-outer),min(take-x,cross)+1):
                    z=take-x-y
                    intersection=2*x+y+beta*mate
                    if intersection%3!=2:
                        continue
                    left=shore(intersection,b-intersection,2,1,root_type if beta else -1,y)
                    right=shore(a-intersection,n-a-b+intersection,1,5,
                                root_type if not beta else -1,cross-y)
                    if not left or not right:
                        continue
                    weight=comb(inner,x)*comb(cross,y)*comb(outer,z)
                    chosen,remainder=divmod(weight*(z,y,x)[special],sizes[special])
                    if remainder:
                        raise ArithmeticError("nonintegral root-edge multiplicity")
                    for other_mate,count in enumerate((weight-chosen,chosen)):
                        if count:
                            tally[a,b,intersection,mate,other_mate] += multiplicity*count*left*right
    return tally


def different_colors(parts, cap):
    n=2*sum(parts)-1
    counts=directed(parts,cap)
    price=sum(min(value,counts[b,a,i,s,r]) for (a,b,i,r,s),value in counts.items())
    # The two ordered witnesses and their colors are assigned to each
    # unordered color pair. Summing ordered colors and dividing by two
    # gives choose(n,2) times the per-ordered-color-pair bound.
    return price*Fraction(comb(n,2),comb(n,9)*partitions(n-9))
