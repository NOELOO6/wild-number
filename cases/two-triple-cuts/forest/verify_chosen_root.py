"""Replay rational square and six-cycle prices for a chosen K52 deletion."""
import argparse
from fractions import Fraction as F
import gzip
import json
from math import ceil, comb
import os
from pathlib import Path
import subprocess
import tempfile

from verify_joint_socket_bands import HERE, UNIT, ABSORPTION, fit_rules, make_tables, six_tables
from distinct_socket_pairs import rooted_prices
from socket_price_transfer import support_bank, different_prices, overlap_credit
from verify_hamiltonian import elementary
from socket_cell_average import conditional_outside_prices

PAIRS = 1275


def table(lo):
    with gzip.open(HERE / f'chosen-root-{lo}.json.gz','rt') as src:
        return json.load(src)


def cover(rows, lo, hi):
    for m in range(lo,hi+1):
        current = [r['bounds'] for r in rows if r['bounds'][0]<=m<=r['bounds'][1]]
        last = 7*PAIRS+3*(PAIRS-m)//2
        h = 114*m-22*PAIRS
        cuts = sorted({0,last+1}|{min(last+1,k) for a,b,d,e,x,y in current for k in (d,e+1)})
        for d,after in zip(cuts,cuts[1:]):
            e = after-1
            first = 10*d+max((h+9)//10,(h-9*d+1)//2)
            stop = 10*e+h
            for x,y in sorted((x,y) for _,_,d0,d1,x,y in current if d0<=d<=e<=d1):
                if x<=first:
                    first=max(first,y+1)
            if first<=stop:
                raise ArithmeticError(f'missing m={m} D={d}..{e} X={first}')


def price(row,cap,classes,outside=None):
    a,b,dl,dh,x,y=row['bounds']
    c,s,k=map(F,row['slopes'])
    if s<0 or (s and not row['minimum'] and not row.get('maximum_square')):
        raise ValueError('a positive square price needs the chosen-root bound')
    constant=max(v-c*(kind%2)-s*(kind//2)-k*n for (kind,n),v in classes.items())
    rooted=rooted_prices(cap,outside) if row['distinct'] else [0]*3
    shared = F(comb(9,4),comb(51,4))*cap(5,47)-overlap_credit(cap) if row['distinct'] else 0
    upper=[]
    for m in range(a,b+1):
        excess=PAIRS-m
        six=min(F(5*dh,2),7*PAIRS+3*excess//2,(2*y-5*dl-114*m+22*PAIRS)//6)
        least=dl
        if row.get('advanced'):
            H=114*m-22*PAIRS
            six=min(six,(2*y-8*dl-H)//4,(22*y-190*dl-5*H)//12)
            least=max(least,-((4*y-46*dl-H)//6),-((23*y-233*dl-4*H)//3))
        if six<least:
            continue
        for triple in range(max(0,excess-m),excess//2+1):
            double=excess-2*triple
            single=m-double-triple
            q=excess+triple
            # Q <= 13 q at a root maximizing q. A minimum-density root
            # gives the weaker Q <= 13 floor(3 excess / 2).
            squares=13*(q if row.get('maximum_square') else 3*excess//2)
            joint=(3825-6*double-9*triple)*shared+sum(n*v for n,v in zip((single,double,triple),rooted))
            upper.append(constant+joint+(c*q+s*squares+k*(six if k>=0 else least))/PAIRS)
    return ceil(UNIT*max(upper))


def verify(lo,part,parts):
    data=table(lo)
    hi=data['upper']; rows=data['rows']
    cover(rows,lo,hi)
    if not 0<=part<parts:
        raise ValueError('invalid shard')
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        programs={}
        advanced=any(r.get('advanced') for r in rows)
        for target,source in [('caps',HERE/'rooted_socket_bounds.cpp'),('mass',HERE/'joint_hub_bounds.cpp'),
                              ('transfer',HERE/'accumulate_cycle_prices.cpp'),('avoid',ABSORPTION/'avoidance.cpp')]:
            programs[target]=work/target
            subprocess.run([os.environ.get('CXX','c++'),'-O2','-std=c++20','-DWILD_NUMBER_GROUPED_REGIONS',
                            '-fsanitize=undefined','-fno-sanitize-recover=all',str(source),'-o',str(programs[target])],check=True)
            if advanced and target in ('caps','mass'):
                programs[target+'-advanced']=work/(target+'-advanced')
                subprocess.run([os.environ.get('CXX','c++'),'-O2','-std=c++20','-DWILD_NUMBER_GROUPED_REGIONS','-DWILD_NUMBER_SIX_FACETS','-fsanitize=undefined','-fno-sanitize-recover=all',str(source),'-o',str(programs[target+'-advanced'])],check=True)
        dirs=make_tables(work,programs['avoid'],lo,hi)
        six_tables(dirs,programs['avoid'],lo,hi)
        fit_rules(dirs,lo,hi,data['bank'],False)
        types=work/'supports.txt'
        masks=support_bank(types,by_squares=True)
        for row in rows[part::parts]:
            bounds=list(map(str,row['bounds']))
            def call(program,mode,h,target):
                if row.get('advanced') and program in ('caps','mass'): program+='-advanced'
                return subprocess.check_output([programs[program],mode,str(h),*bounds,str(target)],cwd=dirs[h],text=True)
            caps={}
            for h in (0,1,2,5):
                for line in call('caps','caps',h,0).splitlines():
                    q,cost=map(int,line.split());caps[h,q]=F(cost,UNIT)
            def cap(h,q):return min(caps[h,q],caps[0,q-h])
            outside=None
            if row.get('advanced'):
                by_count={}
                for line in call('caps','caps-by-count',5,0).splitlines():
                    q,v,cost=map(int,line.split());by_count.setdefault(q,[]).append((v,F(cost,UNIT)))
                outside=conditional_outside_prices(row['bounds'][0],cap,by_count)
            classes=different_prices(cap,programs['transfer'],types,masks,min_size=6 if row['distinct'] else 3,expected_outside=outside)
            u=price(row,cap,classes,outside)
            same=ceil(UNIT*elementary(cap))
            mass,_,_=map(int,call('mass','joint',9,u+same+1).split())
            if (u,same,mass)!=(row['upper'],row['same'],row['mass']) or mass<=u+same:
                raise ArithmeticError(f'changed rational receipt at {bounds}')
        os.chdir(HERE)
    print(f'Recomputed {len(rows[part::parts])} rectangles; cover checked for all {lo} through {hi}.')

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('lower',type=int)
    cli.add_argument('--part',type=int,default=0)
    cli.add_argument('--parts',type=int,default=1)
    args=cli.parse_args()
    verify(args.lower,args.part,args.parts)
