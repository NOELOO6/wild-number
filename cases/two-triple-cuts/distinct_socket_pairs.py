"""Deduplicate rooted triples in the pair moment of a connected nine-socket frame."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import ceil, comb
from cut_transfer import partitions, rooted
from socket_pair_moment import typed_pairings, attached, price_function

FRAMES = comb(51,9)*partitions(42)
SCALE = 10**9


def local_types(labels):
    """The three potential labels are opposite-edge pairs on the four marked points."""
    opposites=[((i,3),tuple(j for j in range(3) if j!=i)) for i in range(3)]
    used={tuple(sorted(edge)) for opposite in opposites[:labels] for edge in opposite}
    return [((),45+labels)]+[((edge,),1) for edge in combinations(range(4),2) if edge not in used]


def rooted_prices(cap, expected_outside=None):
    @cache
    def shore(v,w,h,g,root,cross):
        a,b=v-h,w-g
        if min(a,b)<0 or a%3 or b%3:
            return 0
        ways=typed_pairings(v,w,root)
        if cross>=len(ways) or not ways[cross]:
            return 0
        ratio=Fraction(attached(h,g,a//3,b//3,root)[cross],ways[cross])
        ratio=min(ratio,cap(h,v)*cap(g,w))
        return ceil(ratio*comb(v,h)*comb(w,g)*partitions(a)*partitions(b)*SCALE)

    def priced(labels):
        result=0
        for shared in combinations(range(3),2):
            other=3-sum(shared)
            for visible,multiplicity in local_types(labels):
                mates={v:w for v,w in visible}|{w:v for v,w in visible}
                for b in range(6,46,3):
                    rooted_side=b%2
                    side=set(shared)
                    if rooted_side:
                        side.add(3)
                    if any((v in side)!=(w in side) for v,w in visible):
                        continue
                    fixed_in=len(side)-sum(v in side for v,w in visible)
                    fixed_out=4-len(side)-sum(v not in side for v,w in visible)
                    take=(b+rooted_side)//2-fixed_in
                    remaining=26-fixed_in-fixed_out
                    if not 0<=take<=remaining:
                        continue
                    mate=mates.get(3,-1)
                    edges_in=2-2*(shared in visible)-(mate in shared)
                    edges_out=1-(mate==other)
                    left=shore(2,b-2,2,1,int(mate not in shared) if rooted_side else -1,edges_in)
                    right=shore(1,50-b,1,5,int(mate!=other) if not rooted_side else -1,edges_out)
                    if expected_outside and (b>6 or visible):
                        # Preserve the six-point generic overlap credit at its original price.
                        mandatory=sum(v not in side and v not in mates for v in range(4))
                        avg=expected_outside(1,50-b,remaining,take,mandatory,
                             not rooted_side and mate<0,labels if not visible else 0,rooted_side)
                        right=min(right,avg)
                    result+=multiplicity*comb(remaining,take)*left*right
        return Fraction(result,FRAMES*SCALE**2)
    return [priced(f) for f in (1,2,3)]


def rooted_upper(lo,hi,cap):
    prices=rooted_prices(cap)
    worst=0
    for m in range(lo,hi+1):
        for triples in {max(0,1275-2*m),(1275-m)//2}:
            doubles=1275-m-2*triples
            singles=m-doubles-triples
            hh=(3825-6*doubles-9*triples)*Fraction(comb(9,4),comb(51,4))*cap(5,47)
            worst=max(worst,hh+sum(x*y for x,y in zip(prices,(singles,doubles,triples))))
    return worst


def exterior_upper(cap):
    evaluate=price_function(26,cap,SCALE)
    top=0
    total=0
    for parts in rooted(26):
        counts=evaluate(parts)
        charge=sum(min(v,counts[b,a,i,s,r]) for (a,b,i,r,s),v in counts.items() if min(a,b)>=6)
        top=max(top,charge)
        total+=1
    if total!=1575:
        raise ArithmeticError("incomplete alternating-cycle census")
    return Fraction(1275*top,FRAMES*SCALE**2)
