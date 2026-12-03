"""Independently classify small opposite components and replay the packing coefficients."""

from collections import Counter
from itertools import combinations
from math import comb
from planted_root_free_repair import class_counts,disjoint_selections


def cubic_multigraphs(degrees):
    n=len(degrees)
    pairs=[(a,b) for a in range(n) for b in range(a,n)]
    def visit(i,remaining,edges):
        if i==len(pairs):
            if not any(remaining):
                yield tuple(edges)
            return
        a,b=pairs[i]
        if a and any(remaining[:a]):
            return
        cap=remaining[a]//2 if a==b else min(remaining[a],remaining[b])
        for m in range(cap+1):
            remaining[a]-=m
            remaining[b]-=m
            yield from visit(i+1,remaining,edges+[(a,b)]*m)
            remaining[a]+=m
            remaining[b]+=m
    yield from visit(0,list(degrees),[])


def components(n,edges,skip=None):
    graph=[set() for _ in range(n)]
    for i,(u,v) in enumerate(edges):
        if i!=skip:
            graph[u].add(v);graph[v].add(u)
    count=0
    seen=set()
    for u in range(n):
        if u in seen:continue
        seen.add(u);todo=[u];count+=1
        while todo:
            x=todo.pop()
            for v in graph[x]-seen:
                todo.append(v);seen.add(v)
    return count


def shore_profile(j):
    r=j%2
    result=Counter()
    for es in cubic_multigraphs([3]*j+[1]*r):
        if components(j+r,es)!=1:continue
        bridges=[i for i in range(len(es)) if components(j+r,es,i)>1]
        active={x for i,e in enumerate(es) if i not in bridges for x in e}
        assert (j-r)//2+1 <= len(active)
        if len(active)>=4:
            result["four"]+=1;continue
        loops={x for x,y in es if x==y}
        parallel=Counter(es)
        if j==2:
            if len(loops)==2:
                assert parallel[(0,1)]==1
                result["two loops"]+=1
            else:
                assert parallel[(0,1)]==3
                result["pure pair"]+=1
        elif j==3:
            root_neighbor=next(x for x,y in es if y==j)
            if len(loops)==2:
                assert root_neighbor not in loops
                assert all(tuple(sorted((x,root_neighbor))) in es for x in loops)
                result["two loops"]+=1
            elif len(loops)==1:
                loop=next(iter(loops))
                other=({0,1,2}-{root_neighbor,loop}).pop()
                assert parallel[tuple(sorted((root_neighbor,other)))]==2
                assert tuple(sorted((loop,other))) in es
                result["loop and double edge"]+=1
            else:
                others=tuple(sorted({0,1,2}-{root_neighbor}))
                assert parallel[others]==2
                assert all(parallel[tuple(sorted((root_neighbor,v)))]==1 for v in others)
                result["theta"]+=1
        else:
            assert len(loops)==3
            centers=set(range(j))-loops
            assert len(centers)==j-3
            if j==4:
                center=next(iter(centers))
                assert all(tuple(sorted((center,v))) in es for v in loops)
            else:
                assert parallel[tuple(sorted(centers))]==1
                for y in centers:
                    assert sum(parallel[tuple(sorted((y,x)))] for x in loops|{j})==2
            result["three loops"]+=1
    return result


def poly_packing(groups,r):
    # Multiply the bounded-degree generating factors with nilpotent
    # special-point variables, so repeated special labels vanish.
    poly={(i,0):comb(groups[0],i) for i in range(r+1)}
    for m,v in groups.items():
        if m==0:continue
        old=poly.copy()
        for (i,used),count in old.items():
            if i<r and not used&m:
                key=(i+1,used|m)
                poly[key]=poly.get(key,0)+count*v
    return sum(n for (i,m),n in poly.items() if i==r)


if __name__=='__main__':
    for j in range(2,6):
        print(j,dict(shore_profile(j)))
    for s in range(5):
        for t in range(3):
            if s+2*t>4:continue
            g=class_counts(s,t)
            for r in (2,3,4):
                assert poly_packing(g,r)==disjoint_selections(g,r)
    print('Independent disjoint packing coefficients passed')
