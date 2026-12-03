"""Replay the K52 global square-budget and minimum-density certificates."""
import argparse
from fractions import Fraction
from math import ceil
import gzip
import json
import os
from pathlib import Path
import subprocess
import tempfile

from verify_short_spectra import HERE, UNIT, PAIRS, SCALE, ABSORPTION, prepare, elementary, rooted, price_function


def two_prices(caps, mlo, mhi, dlo, dhi, budget, xmax=None):
    def cap(h,q):
        return min(caps[h,q],caps[0,q-h])
    evaluate=price_function(26,cap,10**9)
    costs={}
    for cycle in rooted(26):
        points=evaluate(cycle)
        v=sum(min(z,points[b,a,i,s,r]) for (a,b,i,r,s),z in points.items())
        key=(int(cycle[0]==2),cycle.count(2),cycle[1:].count(3))
        costs[key]=max(costs.get(key,0),v)
    maxq=min(budget//13,3*(1275-mlo)//2)
    minq=1275-mhi
    q6lo=Fraction(dlo,PAIRS)
    q6hi=min(Fraction(5*dhi,2*PAIRS),7+Fraction(maxq,PAIRS))
    if xmax is not None:
        # Each closed six-set with t labels has at most 15-3t intrinsic
        # triples. Half its distinct triples lower-bound its spoiled divisions.
        ordinary_cap = (2*xmax - 5*dlo - (114*mlo-22*1275)) // 6
        q6hi = min(q6hi, Fraction(ordinary_cap, PAIRS))
        if q6hi < q6lo:
            raise ArithmeticError("infeasible six-cycle enclosure")
    best=None
    for a in [Fraction(i,25) for i in range(11)]+[Fraction(1),Fraction(2)]:
        peak={}
        for (flag,s,k),v in costs.items():
            val=v*SCALE/UNIT-a*s
            if (flag,k) not in peak or val>peak[flag,k]:
                peak[flag,k]=val
        slopes={Fraction(0)}|{(v-w)/(k-j) for (f,k),v in peak.items() for (g,j),w in peak.items() if f==g and k!=j}
        for b in slopes:
            r0,r1=[max(v-b*k for (f,k),v in peak.items() if f==flag) for flag in (0,1)]
            joint=r0+max((r1-r0)*minq,(r1-r0)*maxq)/PAIRS
            joint+=a*budget/PAIRS+max(b*q6lo,b*q6hi)
            if best is None or joint<best:best=joint
    return ceil(best*UNIT),ceil(elementary(cap)*UNIT)


def verify(family,lo):
    hi=lo+4
    square_budget=250 if family=='square' else 13*(3*(1275-lo)//2)
    q=min(square_budget//13,3*(1275-lo)//2)
    cap=7*PAIRS+q
    bank=json.load(gzip.open(HERE/'short-spectra-prices.json.gz'))
    expected=[tuple(map(int,s.split())) for s in (HERE/(family+'-budget-margins.txt')).read_text().splitlines()]
    recorded=[r for r in expected if r[0]==lo]
    if not recorded: raise ValueError('unknown density interval')
    output=[]
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        check,mix,avoid=[work/k for k in ('cap','mix','avoid')]
        for src,exe in ((HERE/'rooted_socket_bounds.cpp',check),(HERE/'joint_hub_bounds.cpp',mix),(ABSORPTION/'avoidance.cpp',avoid)):
            subprocess.run([os.environ.get('CXX','c++'),'-O2','-std=c++20','-fsanitize=undefined',
                            '-fno-sanitize-recover=all',str(src),'-o',str(exe)],check=True)
        dirs=prepare(work,avoid,lo,hi,bank[f'{lo}-{hi}'])
        for part in range(4):
            dl,dh=(cap+1)*part//4,(cap+1)*(part+1)//4-1
            h=114*lo-22*PAIRS
            first=10*dl+max((h+9)//10,(h-9*dl+1)//2)
            last=114*hi-22*PAIRS+10*dh
            for x in range(first,last+1,3500):
                end=min(x+3499,last)
                bounds=(lo,hi,dl,dh,x,end)
                def query(mode,hub,target):
                    cmd=[mix if mode=='joint' else check,mode,hub,*bounds,target]
                    return subprocess.check_output(list(map(str,cmd)),cwd=dirs[hub],text=True)
                caps={}
                for hub in (0,1,2,5):
                    for line in query('caps',hub,0).splitlines():
                        k,v=map(int,line.split())
                        caps[hub,k]=Fraction(v,UNIT)
                upper,same=two_prices(caps,lo,hi,dl,dh,square_budget,end if lo==1251 else None)
                p,cells,tests=map(int,query('joint',9,upper+same+1).split())
                if p<=upper+same: raise ArithmeticError('insufficient forest mass')
                output.append((*bounds,p,upper,same))
            print(f'{family}, m={lo}..{hi}, D={dl}..{dh} checked',flush=True)
        os.chdir(HERE)
    if recorded!=output: raise ArithmeticError('receipt mismatch')
    print(f'{len(output)} intervals independently regenerated')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family',choices=['square','density'])
    parser.add_argument('lower',type=int)
    args=parser.parse_args()
    verify(args.family,args.lower)
