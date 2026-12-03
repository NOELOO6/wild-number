"""Check the conditional lower mean on exact proper K52 matchings."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check_grouped_regions import factor
from socket_cell_average import AvoidanceHull, expected_root_count


def event_mean(H, free, chosen, mandatory):
    block={x:i for i,pair in enumerate(free) for x in pair}
    live=set(block)|set(mandatory)
    counts=Counter()
    for T in H:
        if all(x in live for x in T):
            counts[len({block[x]for x in T if x in block})]+=1
    return sum(Fraction(n*comb(len(free)-k,chosen),comb(len(free),chosen)) for k,n in counts.items())


def run(seed):
    n=51
    colors=factor(n,seed)
    H=Counter()
    for row in colors:
        for u in range(n):
            if u<row[u]<n:
                H[tuple(sorted((row[n],u,row[u])))]+=1
    rng=random.Random(seed)
    tested=0
    for _ in range(400):
        d=rng.choice(colors)
        edges=[(u,d[u])for u in range(n)if u<d[u]<n]
        free=rng.sample(edges,rng.randrange(26))
        left=set(range(n))-{x for e in free for x in e}
        mandatory=set(rng.sample(sorted(left),rng.randrange(len(left)+1)))
        chosen=rng.randrange(len(free)+1)
        actual=event_mean(H,free,chosen,mandatory)
        lower=expected_root_count(len(H),len(free),chosen,len(mandatory),d[n] in mandatory)
        assert lower<=actual, (len(free),chosen,len(mandatory),lower,actual)
        tested+=1
    # Only the generic mixed-color argument uses averaging across the different colors.
    for R in rng.sample(sorted(H),12):
        for shared in combinations(R,2):
            for beta in (0,1):
                inside=set(shared)|({n} if beta else set())
                named=set(R)|{n}
                averages=[]
                f=H[R]
                chosen=rng.randrange(20)
                for d in colors:
                    if any(d[x] in named for x in named):
                        continue
                    mandatory={d[x] for x in named-inside}
                    excluded=named|{d[x] for x in named}
                    free=[(u,d[u])for u in range(n)if u not in excluded and u<d[u]<n]
                    averages.append(event_mean(H,free,chosen,mandatory))
                assert len(averages)==45+f
                lower=expected_root_count(len(H),22,chosen,2-beta,not beta,f,beta)
                assert lower<=sum(averages)/len(averages)
                tested+=1
    # A common upper hull bounds every two-point distribution with the specified mean.
    data=[(0,Fraction(3,4)),(2,Fraction(1,2)),(3,Fraction(3,5)),(7,Fraction(1,10))]
    hull=AvoidanceHull(data)
    for (i,a),(j,b) in combinations(data,2):
        for r in range(11):
            t=Fraction(r,10)
            assert hull.at(t*i+(1-t)*j)>=t*a+(1-t)*b
    return tested

if __name__=='__main__':
    print("proper-coloring profiles",run(571)+run(787))
