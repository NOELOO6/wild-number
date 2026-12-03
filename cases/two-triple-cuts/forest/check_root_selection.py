"""Cross-check full K52 root spectra against four- and six-set enumeration."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
import random
from check_grouped_regions import factor
from root_selection import (cycle_parts,root_histogram,compatible_six_totals,
                            centered_envelope,two_box_offsets,simultaneous_upper_bound,tilted_price,
                            decorated_spectra,marked_statistics)


def cycle_decomposition(c,d):
    remaining=set(range(len(c)))
    parts=[]
    while remaining:
        start=next(iter(remaining));v=start; component=set()
        while v not in component:
            component.add(v);component.add(c[v])
            v=d[c[v]]
        assert v==start
        remaining.difference_update(component)
        parts.append(component)
    return parts


def audit(seed):
    rows=factor(51,seed)
    vertices=range(52)
    blocks={k:Counter() for k in (2,3)}
    for row in rows:
        edges=[(1<<v)|(1<<w) for v,w in enumerate(row) if v<w]
        for k,tab in blocks.items():
            for picked in combinations(edges,k):tab[sum(picked)]+=1
    Q=sum(comb(t,2) for t in blocks[2].values())
    G=sum(comb(t,2) for t in blocks[3].values())
    D=sum(t-1 for t in blocks[3].values())
    # The graph computations on actual supports do not use the alternating words.
    q=[0]*52;d=[D]*52;c=[G]*52;ex=[0]*52
    for size,tab in blocks.items():
        for support,t in tab.items():
            if t<2:continue
            for _ in range(2*size):
                bit=support&-support;r=bit.bit_length()-1;support^=bit
                if size==2:q[r]+=comb(t,2);ex[r]+=t-1
                else:d[r]-=t-1;c[r]-=comb(t,2)
    assert sum(q)==4*Q and sum(c)==46*G and sum(d)==46*D
    assert all(compatible_six_totals(q[r],d[r],c[r],D,G,Q) for r in vertices)
    marked=[Counter() for r in vertices]
    freq=Counter()
    exact=[[0]*4 for _ in vertices]
    for a,b in combinations(rows,2):
        components=cycle_decomposition(a,b)
        word=tuple(sorted(len(C)//2 for C in components))
        freq[word]+=1
        tagged=[(C,blocks[len(C)//2][sum(1<<v for v in C)] if len(C) in (4,6) else 0)
                for C in components]
        rich=sum(len(C)==4 and t==3 for C,t in tagged)
        sixes=tuple(sum(len(C)==6 and t==k for C,t in tagged) for k in range(2,6))
        charges={(j,t):z for j,t,_,z in marked_statistics(word,rich,sixes)}
        for C,t in tagged:
            for r in C:
                marked[r][word,len(C)//2]+=1
                vals=charges[len(C)//2,t]
                for i in range(4):exact[r][i]+=vals[i]
    aggregate=Counter()
    for r in vertices:
        assert sum(n for (p,j),n in marked[r].items() if j==2)==q[r]
        assert sum(n for (p,j),n in marked[r].items() if j==3)==G-c[r]
        assert sum(marked[r].values())==1275
        assert exact[r]==[30*z for z in (ex[r],q[r],d[r],c[r])]
        aggregate+=marked[r]
    for p,n in freq.items():
        assert all(aggregate[p,j]==k*n for j,k in root_histogram(p).items())
    for weights in [(1,0),(0,-3),(127,-29),(-113,42)]:
        assert sum(sum(n*tilted_price(j==2,j==3,p.count(2),p.count(3),weights)
                       for (p,j),n in marks.items()) for marks in marked)==0
    return len(freq),Q,G,D


def transportation_test():
    rng=random.Random(1776)
    catalog=cycle_parts(26)
    states=[(p,j) for p in catalog for j in root_histogram(p)]
    assert len(states)==1575
    A={k:rng.randrange(-100,100) for k in states}
    B={k:rng.randrange(-100,100) for k in states}
    a,b=(2,A),(3,B)
    plain,one_rows=centered_envelope([a,b])
    for n in (0,1,11,26,38,51,52):
        oa,ob=two_box_offsets(a,b,n)
        v,out=simultaneous_upper_bound([(*a,oa),(*b,ob)],[n,52-n])
        assert v<=plain
        for p in catalog:
            gains=sorted((a[0]*A[p,j]-b[0]*B[p,j] for j,k in root_histogram(p).items() for _ in range(k)), reverse=True)
            total=sum(k*b[0]*B[p,j] for j,k in root_histogram(p).items())+sum(gains[:n])
            assert out[p]==Fraction(total,52)
    return len(catalog),len(states)

if __name__=='__main__':
    print('unmarked spectra, marked spectra:',*transportation_test())
    checked=0
    for p,rich,sixes in decorated_spectra():
        rows=list(marked_statistics(p,rich,sixes))
        assert sum(n for _,_,n,_ in rows)==52
        independently=[4*(30*p.count(2)-10*rich),120*p.count(2),
                       46*sum((60//t)*k for t,k in enumerate(sixes,2)),1380*p.count(3)]
        assert [sum(n*z[i] for _,_,n,z in rows) for i in range(4)]==independently
        checked+=1
    print('exact decorated spectra:',checked)
    for seed in (702,5105):
        print('proper K52 census (spectra,squares,sixes,excess):',*audit(seed))
