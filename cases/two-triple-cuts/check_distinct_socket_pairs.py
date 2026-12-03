"""Independently enumerate the rooted triple and marked matching classifications."""
from collections import Counter
from itertools import combinations
from math import comb
from random import Random


def factorization(n,seed):
    m=n-1
    colors=[]
    for c in range(m):
        matching=[None]*n
        for u,v in [(m,c)]+[((c-j)%m,(c+j)%m) for j in range(1,n//2)]:
            matching[u]=v;matching[v]=u
        colors.append(matching)
    rng=Random(seed)
    for _ in range(40):
        u,v=rng.sample(range(m),2)
        a,b=colors[u],colors[v]
        k=rng.randrange(n);component=[];seen=set()
        while k not in seen:
            seen.add(k);component.append(k)
            k=(a if len(component)%2 else b)[k]
        for k in component:
            a[k],b[k]=b[k],a[k]
    return colors


def main():
    f_seen=set()
    trials=0
    for n in (10,16,52):
        for seed in range(4):
            matchings=factorization(n,seed)
            root=n-1
            members={}
            for c,mat in enumerate(matchings):
                for u,v in enumerate(mat):
                    if u<v<root:
                        key=tuple(sorted((mat[root],u,v)))
                        members.setdefault(key,[]).append(c)
            hist=Counter(map(len,members.values()))
            f_seen.update(hist)
            pair_degree=Counter(e for triple in members for e in combinations(triple,2))
            assert (sum(v*(v-1)//2 for v in pair_degree.values())==
                    3*comb(root,2)-6*hist[2]-9*hist[3])
            for triple,labels in members.items():
                f=len(labels)
                four=(*triple,root)
                local=Counter()
                for c,mat in enumerate(matchings):
                    if c in labels:
                        continue
                    visible=tuple((i,j) for i,j in combinations(range(4),2) if mat[four[i]]==four[j])
                    local[visible]+=1
                assert local[()]==n-7+f
                used={tuple(sorted(pair)) for c in labels for pair in combinations(range(4),2)
                      if matchings[c][four[pair[0]]]==four[pair[1]]}
                assert {x[0] for x in local if x}==set(combinations(range(4),2))-used
                assert all(count==1 for edges,count in local.items() if edges)
            if n>16: continue
            for triple,labels in list(members.items())[::7]:
                four=(*triple,root)
                for c,mat in enumerate(matchings):
                    if c in labels: continue
                    edges=[{u,v} for u,v in enumerate(mat) if u<v]
                    visible=[(i,j) for i,j in combinations(range(4),2) if mat[four[i]]==four[j]]
                    for shared in combinations(range(3),2):
                        expected=Counter()
                        for mask in range(1<<len(edges)):
                            chosen=set().union(*(e for j,e in enumerate(edges) if mask>>j&1))
                            if tuple(i for i in range(3) if four[i] in chosen)!=shared:continue
                            b=len(chosen)-(root in chosen)
                            if b%3 or b<6 or b>n-7: continue
                            expected[b]+=1
                        for b in range(6,n-6,3):
                            side=set(shared)|({3} if b%2 else set())
                            consistent=all((i in side)==(j in side) for i,j in visible)
                            fi=len(side)-sum(i in side for i,j in visible)
                            fo=4-len(side)-sum(i not in side for i,j in visible)
                            draw=(b+b%2)//2-fi
                            count=comb(n//2-fi-fo,draw) if consistent and 0<=draw<=n//2-fi-fo else 0
                            assert count==expected[b]
                            trials+=1
    assert f_seen=={1,2,3}
    print(f"All three rooted multiplicities and {trials} marked support counts matched direct enumeration.")


if __name__=="__main__":
    main()
