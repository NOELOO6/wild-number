"""Independently check both rooted marks and the common ordinary intersection."""
from collections import Counter
from itertools import combinations
from check_conditional import components, matchings, partitions as layouts
from cut_transfer import rooted
from joint_transfers import joint_directed, joint_table


def check(parts):
    c,d = matchings(parts)
    root = 2
    cmate, = [e^root for e in c if e&root]
    dmate, = [e^root for e in d if e&root]
    tally=Counter()
    actual=Counter()
    pts=[i for i in range(10) if (1<<i)!=root]
    for blocks in layouts(pts):
        comp = components((root,*blocks),c)
        if len(comp)!=2: continue
        old = min((mask & ~root for mask in comp),key=int.bit_count)
        dcon = len(components((root,*blocks),d))==1
        for u,v in combinations(pts,2):
            m=1<<u|1<<v
            after=[t^m if (m&t).bit_count()==1 else t for t in blocks]
            if len(components((root,*after),c))!=1:continue
            for before,new in zip(blocks,after):
                if before==new or any(e&(new|root) not in (0,e) for e in d):continue
                key=((old&new).bit_count(),int(bool(cmate&new)),int(bool(dmate&old)))
                tally[key]+=1
                if dcon: actual[key]+=1
    calc=joint_directed(parts)[1][1]
    assert tally==calc, (parts,tally,calc)
    for (i,eta,gamma),n in actual.items():
        assert n==actual[i,gamma,eta]
    bound=joint_table(parts)[1][1]
    assert sum(actual.values())<=bound<=sum(tally.values())
    print(parts, 'direct',sum(actual.values()), 'joint bound',bound,'directed',sum(tally.values()))


if __name__=='__main__':
    for parts in rooted(5):check(parts)
