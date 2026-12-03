"""Check single rooted block repairs and the mixed closed six-set exclusion."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from random import Random
from repair_distribution import bridge_counts, connected, pairings
from fractions import Fraction


def circle(n):
    return [tuple((c, n) if k == 0 else ((c+k)%n,(c-k)%n)
                  for k in range((n+1)//2)) for c in range(n)]


def layouts(points):
    if not points:
        yield ()
        return
    for a,b in combinations(points[1:],2):
        for tail in layouts(tuple(v for v in points[1:] if v not in (a,b))):
            yield ((points[0],a,b),*tail)


def groups(n,blocks,matching,skip=-1):
    p=list(range(n+1))

    def find(x):
        while p[x]!=x:x=p[x]
        return x

    for a,b,c in blocks:
        p[find(a)]=find(c);p[find(b)]=find(c)
    for i,(a,b) in enumerate(matching):
        if i!=skip:p[find(a)]=find(b)
    return tuple(find(i) for i in range(n+1))


def check(n):
    colors=circle(n)
    partners=[{x:y for a,b in mat for x,y in ((a,b),(b,a))} for mat in colors]
    rooted={tuple(sorted((c,a,b))) for c,m in enumerate(colors)
            for a,b in m if n not in (a,b)}
    # Clubs of prescribed small rooted and unrooted cuts for this fixed factorization.
    sixes={frozenset(x for pair in edges for x in pair) for mat in colors
           for edges in combinations([e for e in mat if n not in e],3)}
    examples=layouts(tuple(range(n))) if n==9 else (
        tuple(tuple(row[i:i+3]) for i in range(0,n,3))
        for row in (Random(17000+k).sample(range(n),n) for k in range(200)))
    stats=Counter()
    for blocks in examples:
        marked=[tuple(sorted(b)) for b in blocks if tuple(sorted(b)) in rooted]
        if len(marked)!=1:continue
        T=marked[0];S=set(T);rem=set(range(n))-S
        inside=[c for c,mt in enumerate(partners) if all(mt[x] in S|{n} for x in S)]
        mixed=[R for R in sixes if S<=R]
        f=len(inside)
        assert len(mixed)<=(n-6+f)+(3-f)*((n-5)//2)
        # Actual cuts after planting exactly those found by the proposed residual test.
        extra=[b for b in blocks if set(b)!=S]
        residual=(not any(set(q)|S in sixes for q in extra) and
                  not any(set(q)|set(r) in sixes for q,r in combinations(extra,2)))
        closed=not any(frozenset(set(q)|set(r)) in sixes for q,r in combinations(blocks,2))
        assert residual==closed
        state=[groups(n,blocks,mat) for mat in colors]
        size=[len(set(g)) for g in state]
        if any(size[c]!=2 for c in inside):continue
        need=set(inside)|{c for c in range(n) if size[c]==2}
        bridge={}
        for c in need:
            tips=set()
            for edge,(a,b) in enumerate(colors[c]):
                if len(set(groups(n,blocks,colors[c],edge)))>size[c]:tips.update((a,b))
            bridge[c]=tips
        absent={u:(bridge[u]&rem if u in inside else set()) for u in T}
        moves=0
        for u in T:
            for v in rem:
                nxt=tuple(tuple(v if x==u else u if x==v else x for x in b) for b in blocks)
                intrinsic=all(len(set(groups(n,nxt,colors[c])))==1 for c in inside)
                assert intrinsic==(v not in absent[u])
                moves+=intrinsic
                if not intrinsic:continue
                for c in need-set(inside):
                    across=state[c][u]!=state[c][v]
                    expected=across and (u not in bridge[c] or v not in bridge[c])
                    actual=len(set(groups(n,nxt,colors[c])))==1
                    assert actual==expected
                    stats['one-extra comparisons']+=1
        assert moves==3*(n-3)-sum(len(absent[u]) for u in T)
        stats['rooted layouts']+=1
    print(n,dict(stats))
    assert stats['rooted layouts'] and (n==9 or stats['one-extra comparisons'])


def check_motifs():
    n=15
    cols=circle(n)
    rooted={frozenset((c,a,b)) for c,mat in enumerate(cols) for a,b in mat if n not in (a,b)}
    sixes={frozenset(k for e in edges for k in e) for mat in cols
           for edges in combinations([e for e in mat if n not in e],3)}
    T=frozenset((0,1,14))
    region=set(range(n))-T
    triples=[frozenset(t) for t in combinations(region,3) if frozenset(t) not in rooted]
    neighbors={t:[u for u in triples if t.isdisjoint(u) and t|u in sixes] for t in triples}
    degrees=lambda q:min(comb(q-3,3),min(n-6,q-3)+(3*((q-4)//2)))
    oriented=sum(map(len,neighbors.values()))
    paths=claws=triangles=0
    for a in triples:
        assert len(neighbors[a])<=degrees(12)
        for b in neighbors[a]:
            following=[c for c in neighbors[b] if a.isdisjoint(c)]
            assert len(following)<=degrees(9)
            for c in following:
                triangles+=a in neighbors[c]
                paths+=sum(a.isdisjoint(d) and b.isdisjoint(d) for d in neighbors[c])
                claws+=sum(a.isdisjoint(d) and c.isdisjoint(d) for d in neighbors[b])
    assert triangles%6==0 and paths%2==0 and claws%6==0
    assert triangles<=oriented*degrees(9)
    assert max(paths,claws)<=oriented*degrees(9)*degrees(6)
    print('Direct exterior motif counts:',triangles//6,paths//2,claws//6)


def exterior():
    n=pairings(48)
    connected_mass=Fraction(connected((0,0,0,16)),n)
    extra=sum(Fraction(comb(16,j)*connected((0,0,0,j))*connected((0,0,0,16-j)),n)
              for j in (4,6))
    print('Connected exterior:',connected_mass,'single additional long label:',extra)
    return connected_mass,extra


if __name__=='__main__':
    check(9)
    check(15)
    check_motifs()
    exterior()
