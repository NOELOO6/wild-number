"""Extend minimum-square-root selection while allowing all ordinary six-cycles."""
from verify_root_cycles import make_tables, write_rules, six_rules
import argparse
from fractions import Fraction
from math import ceil
import gzip
import json
import os
from pathlib import Path
import subprocess
import tempfile

from verify_short_spectra import HERE, UNIT, PAIRS, SCALE, ABSORPTION, MINIMUM, prepare, elementary, rooted, price_function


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


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lower',type=int)
    parser.add_argument('dband',type=int)
    parser.add_argument('output',type=Path)
    parser.add_argument('--minimum-density',action='store_true')
    parser.add_argument('--coupled', action='store_true')
    args=parser.parse_args()
    if args.coupled:
        if args.lower not in (1236,1241,1246,1251) or not args.minimum_density:
            parser.error('unsupported coupled band')
        lo,hi=args.lower,args.lower+4
    else:
        lo,hi=next(band for band in MINIMUM if band[0]==args.lower)
    # A root minimizing m forces the global square count below 13 times
    # the largest local square count allowed at that minimum.
    budget=13*(3*(1275-lo)//2) if args.minimum_density else 250
    q=min(budget//13,3*(1275-lo)//2)
    cap=7*PAIRS+q
    j=args.dband
    if j not in range(4):raise ValueError(j)
    dlo,dhi=(cap+1)*j//4,(cap+1)*(j+1)//4-1
    overall=args.output.resolve()
    bank=json.load(gzip.open(HERE/'short-spectra-prices.json.gz'))
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        check,mix,avoid=[work/k for k in ('cap','mix','avoid')]
        for src,exe in ((HERE/'rooted_socket_bounds.cpp',check),(HERE/'joint_hub_bounds.cpp',mix),(ABSORPTION/'avoidance.cpp',avoid)):
            subprocess.run([os.environ.get('CXX','c++'),'-O2','-std=c++20','-fsanitize=undefined','-fno-sanitize-recover=all',str(src),'-o',str(exe)],check=True)
        if args.coupled:
            dirs=make_tables(work,avoid,lo,hi)
            write_rules(dirs,lo,hi,overall.with_suffix('.nine.json.gz'))
            six_rules(dirs,avoid,lo,hi,overall.with_suffix('.six.json.gz'))
        else:
            dirs=prepare(work,avoid,lo,hi,bank[f'{lo}-{hi}'])
        H=114*lo-22*1275
        first=10*dlo+max((H+9)//10,(H-9*dlo+1)//2)
        last=114*hi-22*1275+10*dhi
        rows=[]
        for x in range(first,last+1,3500):
            end=min(last,x+3499)
            def query(mode,h,target):
                cmd=[mix if mode=='joint' else check,mode,h,lo,hi,dlo,dhi,x,end,target]
                return subprocess.check_output(list(map(str,cmd)),cwd=dirs[h],text=True)
            caps={}
            for h in (0,1,2,5):
                for line in query('caps',h,0).splitlines():
                    k,v=map(int,line.split());caps[h,k]=Fraction(v,UNIT)
            upper,same=two_prices(caps,lo,hi,dlo,dhi,budget,end if args.coupled else None)
            p,cells,tests=map(int,query('joint',9,upper+same+1).split())
            if p<=upper+same:raise ArithmeticError('insufficient margin')
            print(f'm={lo}..{hi} D={dlo}..{dhi} X={x}..{end} margin={p-upper-same}',flush=True)
            rows.append((lo,hi,dlo,dhi,x,end,p,upper,same))
        overall.write_text(''.join(' '.join(map(str,r))+'\n' for r in rows))
        os.chdir(HERE)
if __name__=='__main__':
    main()
