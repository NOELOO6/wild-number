"""Check the K51 shared-pair argument with both ordinary squares and six-cycles."""
import argparse
from fractions import Fraction
from math import ceil, comb
import os
from pathlib import Path
import subprocess
import tempfile
import gzip
import json

from verify_hamiltonian import HERE, ABSORPTION, files, prices, elementary
from cut_transfer import rooted, partitions
from socket_pair_moment import price_function

UNIT=10**12
BUDGET=250

def band_cost(caps):
    def cap(h,q):
        return min(caps[h,q],caps[0,q-h])
    evaluate=price_function(26,cap,10**9)
    maximum={}
    for t in rooted(26):
        if t[0]<3: continue
        cells=evaluate(t)
        cost=sum(min(v,cells[b,a,i,s,r]) for (a,b,i,r,s),v in cells.items())
        defects=t.count(2)+t[1:].count(3)
        maximum[defects]=max(maximum.get(defects,0),cost)
    scale=Fraction(UNIT*1275,10**18*comb(51,9)*partitions(42))
    baseline=maximum[0]*scale
    increment=max(Fraction((v-maximum[0]),k)*scale for k,v in maximum.items() if k)
    return ceil(baseline),ceil(increment),ceil(UNIT*elementary(cap))

def check(work,checker,small_regions,output):
    def query(mode,h,lo,hi):
        return subprocess.check_output([str(checker),mode,str(h),str(lo),str(hi),str(BUDGET)],
                                       cwd=work/str(h),text=True)
    rows=[]
    current=58650
    for upper in range(62800,117300+10*BUDGET+4150,4150):
        hi=min(upper,117300+10*BUDGET)
        if hi<current:break
        caps={}
        for h in (0,1,2,5):
            for line in query('caps',h,current,hi).splitlines():
                q,p=map(int,line.split())
                caps[h,q]=Fraction(p,UNIT)
        base,extra,one=band_cost(caps)
        least=None
        for lo in range(current,hi+1,small_regions):
            top=min(hi,lo+small_regions-1)
            short,forward=map(int,query('long',9,lo,top).split())
            _,reverse=map(int,query('long',0,lo,top).split())
            p=short-forward-reverse
            gap=1275*(150*p-base-one)-BUDGET*extra
            least=gap if least is None else min(gap,least)
            if gap<=0:
                raise ArithmeticError(f'no margin at X={lo}..{top}: {gap}/(1275*10^12)')
            rows.append((lo,top,p,base,extra,one))
        print(f'{current}..{hi} minimum scaled margin {least}',flush=True)
        current=hi+1
    if current!=117301+10*BUDGET:raise ArithmeticError('incomplete global X range')
    receipt=''.join(' '.join(map(str,r))+'\n' for r in rows)
    if output:output.write_text(receipt)
    elif receipt!=(HERE/'mixed-cycle-margins.txt').read_text():raise ArithmeticError('receipt differs')
    print(f'{len(rows)} checked intervals; full ordinary short-cycle budget {BUDGET}.',flush=True)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--write-table',type=Path)
    args=parser.parse_args()
    output=args.write_table.resolve() if args.write_table else None
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        checker=work/'bounds';avoid=work/'avoid'
        for source,exe in ((HERE/'hub_pair_bounds.cpp',checker),(ABSORPTION/'avoidance.cpp',avoid)):
            subprocess.run([os.environ.get('CXX','c++'),'-std=c++20','-O2','-fsanitize=undefined',
                            '-fno-sanitize-recover=all',str(source),'-o',str(exe)],check=True)
        for h in (0,1,2,5,9):
            files(work/str(h),avoid,h)
        bank=json.load(gzip.open(HERE/'hamiltonian-hub-prices.json.gz'))
        for h,direction in ((0,'reverse'),(9,'forward')):
            os.chdir(work/str(h))
            prices(direction,None,bank)
        check(work,checker,480,output)
        os.chdir(HERE)

if __name__=='__main__':
    main()
