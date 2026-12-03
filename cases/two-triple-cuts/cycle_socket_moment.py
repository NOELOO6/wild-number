"""Share the rooted-square and ordinary six-cycle counts across the K51 moment charges."""
from fractions import Fraction
from math import comb
from cut_transfer import rooted
from distinct_socket_pairs import FRAMES, SCALE, rooted_prices
from socket_pair_moment import price_function


def exterior_classes(cap):
    evaluate=price_function(26,cap,SCALE)
    prices={}
    count=0
    for parts in rooted(26):
        values=evaluate(parts)
        score=sum(min(v,values[b,a,i,s,r]) for (a,b,i,r,s),v in values.items() if min(a,b)>=6)
        kind=int(parts[0]==2),parts[1:].count(3)
        prices[kind]=max(prices.get(kind,0),score)
        count+=1
    if count!=1575:
        raise ArithmeticError("incomplete two-color classification")
    prices={kind:Fraction(1275*score,FRAMES*SCALE**2)for kind,score in prices.items()}
    return prices


def joint_cost(lo,hi,min_duplicate,max_duplicate,cap,prices=None,root_pair_credit=0,expected_outside=None):
    if prices is None:
        prices=exterior_classes(cap)
    root_prices=rooted_prices(cap,expected_outside)
    roots=[]
    for m in range(lo,hi+1):
        for n3 in {max(0,1275-2*m),(1275-m)//2}:
            n2=1275-m-2*n3
            n1=m-n2-n3
            hh=(3825-6*n2-9*n3)*(Fraction(comb(9,4),comb(51,4))*cap(5,47)-root_pair_credit)
            roots.append((hh+sum(n*p for n,p in zip((n1,n2,n3),root_prices)),Fraction(1275-m+n3,1275)))
    slopes={Fraction(0)}|{(a-b)/(i-j) for (_,i),a in prices.items() for (_,j),b in prices.items() if i!=j}
    def bound(slope):
        base=[max(cost-slope*k for (r,k),cost in prices.items() if r==flag) for flag in (0,1)]
        root_max=max(root+(1-f)*base[0]+f*base[1] for root,f in roots)
        return root_max+max(slope*Fraction(min_duplicate,1275),slope*Fraction(5*max_duplicate,2550))
    return min(map(bound,slopes))
