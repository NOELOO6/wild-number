"""Exact finite charges for a common root-free repair of the old failures at K51."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, prod

DENOM = tuple(prod(comb(47-3*i,2) for i in range(r)) for r in range(6))


def saturated_links():
    """There is no K4 in the common link graph of two tips."""
    pts=range(4)
    choices=[]
    for p in permutations((1,2,3)):
        order=(0,)+p
        arcs={(order[i],order[(i+1)%4]) for i in pts}
        own={frozenset((i,j)) for i,j in combinations(pts,2)
             if (i,j) not in arcs and (j,i) not in arcs}
        assert len(own)==2
        choices.append((arcs,own))
    assert len(choices)==6
    assert not any(not a&b and not x&y for (a,x),(b,y) in product(choices,repeat=2))


def common_link_triangles():
    """Independent enumeration of K4-free subcubic graphs through six vertices."""
    for n in (4,5,6):
        es=list(combinations(range(n),2))
        for mask in range(1<<len(es)):
            g=[set() for _ in range(n)]
            for i,(x,y) in enumerate(es):
                if mask >> i & 1:
                    g[x].add(y)
                    g[y].add(x)
            if max(map(len,g))>3:
                continue
            if any(all(y in g[x] for x,y in combinations(q,2)) for q in combinations(range(n),4)):
                continue
            triangles=sum(all(y in g[x] for x,y in combinations(q,2))
                          for q in combinations(range(n),3))
            assert triangles<=n//2


def class_counts(single,dual):
    """Oriented bad blocks indexed by their exact subset of special vertices."""
    k=single+dual
    groups={0:3*(48-k)}
    for bits in range(1,1<<k):
        size=bits.bit_count()
        doubles=(bits>>single).bit_count()
        if size==1:
            groups[bits]=(9,141)[doubles]
        elif size==2:
            groups[bits]=(7,51,138)[doubles]
        elif size==3:
            groups[bits]=3
    return groups


def disjoint_selections(groups,r):
    """Count an upper bound on unordered sets with disjoint special labels."""
    special=[m for m in groups if m]
    total=0
    for n in range(min(r,len(special))+1):
        for chosen in combinations(special,n):
            if any(x&y for x,y in combinations(chosen,2)):
                continue
            total+=prod(groups[m] for m in chosen)*comb(groups[0],r-n)
    return total


def cost_terms(s,t):
    k=s+t
    g=class_counts(s,t)
    # Number of nonexceptional all-six-free-row blocked triples.
    p=(48-k)//2+3*k+comb(k,3)
    # For an unrooted two-block pure pair the matching maps one triple to
    # the other. An exceptional partner has to contain a specified socket.
    pure_pairs=comb(p,2)+(3*p if t==2 else 0)
    # More permissive bound when only two matching edges cross between
    # two blocks: each exceptional block uses the same two dual sockets.
    unrestricted_pairs=comb(p,2)+(46*p if t==2 else 0)
    o=144+6*s+138*t+3*comb(k,2)+43*comb(t,2)
    opaque_pairs=o*(1+k)//2
    two_loops=min(comb(o,2),disjoint_selections(g,2))
    three_loops=min(comb(o,3),disjoint_selections(g,3))
    # The first loop fixes the color and therefore the root partner. Count
    # possible two additional nonbridge tips at that prescribed root vertex.
    loop_and_cycle=0
    for used,n in g.items():
        a=s-(used&((1<<s)-1)).bit_count()
        b=t-(used>>s).bit_count()
        loop_and_cycle+=n*(3+2*a+46*b+comb(a+b,2))
    return (
        Fraction(pure_pairs+opaque_pairs,DENOM[2]),
        Fraction(disjoint_selections(g,4),DENOM[4]),
        Fraction(two_loops+loop_and_cycle+4*unrestricted_pairs,DENOM[3]),
        Fraction(three_loops,DENOM[4]),
        Fraction(156*three_loops,DENOM[5]),
    )


def check():
    saturated_links()
    common_link_triangles()
    worst=0
    for s in range(5):
        for t in range(3):
            if s+2*t>4:
                continue
            fees=cost_terms(s,t)
            total=sum(fees)
            worst=max(worst,total)
            assert total<Fraction(1975,10**6)
            print(s,t,*[f'{float(c)*10**6:.3f}' for c in fees],
                  f'total {float(total)*10**6:.3f}')
    assert worst==sum(cost_terms(0,2))
    for t_max, margin in [(0, 725), (1, 565)]:
        selected = max(sum(cost_terms(s,t)) for t in range(t_max+1)
                       for s in range(5-2*t))
        assert Fraction(1999,10**6)-selected > Fraction(margin,10**6)
        print("Maximum charge with at most", t_max, "doubly special points", selected)
    print('Worst exact charge',worst)
    print('Certified conditional mass above',Fraction(1999,10**6)-worst)


if __name__=='__main__':
    check()
