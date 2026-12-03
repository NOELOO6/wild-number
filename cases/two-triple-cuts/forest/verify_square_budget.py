"""Price all 407 square-bearing rooted pair types separately by their square count."""
from fractions import Fraction
from math import ceil, comb
import os
import re
from pathlib import Path
import subprocess
import tempfile

from verify_hamiltonian import HERE, ABSORPTION, files
from cut_transfer import partitions, rooted
from socket_pair_moment import price_function

UNIT = 10**12
FIRST_END = 60482

def all_square_prices(cap):
    types = [t for t in rooted(26) if t[0] >= 3 and 2 in t and 3 not in t[1:]]
    if len(types) != 407:
        raise ArithmeticError("incomplete square-bearing cycle census")
    price = price_function(26,cap,10**9)
    worst = [0]*12
    for t in types:
        cells = price(t)
        total = sum(min(v,cells[b,a,i,s,r]) for (a,b,i,r,s),v in cells.items())
        k=t.count(2)
        worst[k]=max(worst[k],total)
    scale = Fraction(UNIT*1275,10**18*comb(51,9)*partitions(42))
    return [ceil(val*scale) for val in worst[1:]]

def main():
    rows=[tuple(map(int,s.split())) for s in (HERE/'sparse-cycle-margins.txt').read_text().splitlines()]
    if len(rows)!=17 or rows[0][:2]!=(58650,FIRST_END) or rows[-1][1]!=117300:
        raise ArithmeticError("incomplete base table")
    tables=[]
    with tempfile.TemporaryDirectory() as td:
        work=Path(td); pairs=work/'pair-bounds'; avoid=work/'avoidance'
        for source,exe in ((HERE/'hub_pair_bounds.cpp',pairs),(ABSORPTION/'avoidance.cpp',avoid)):
            subprocess.run([os.environ.get('CXX','c++'),'-O2','-std=c++20','-fsanitize=undefined',
                            '-fno-sanitize-recover=all',str(source),'-o',str(exe)],check=True)
        for h in (0,1,2,5):
            files(work/str(h),avoid,h)
        for lo,hi in ((58650,FIRST_END),(FIRST_END+1,117300)):
            caps={}
            for h in (0,1,2,5):
                out=subprocess.check_output([str(pairs),'caps',str(h),str(lo),str(hi)],
                                            cwd=work/str(h),text=True)
                for line in out.splitlines():
                    q,v=map(int,line.split())
                    caps[h,q]=Fraction(v,UNIT)
            values=all_square_prices(lambda h,q:min(caps[h,q],caps[0,q-h]))
            tables.append(values)
            print(f'{lo}..{hi} {values}',flush=True)
    budgets=[]
    for lo,hi,p,d,s in rows:
        costs=tables[int(lo>FIRST_END)]
        # One square-free pair costs at most d/1275. A type with k
        # squares costs at most (d + k*penalty)/1275 in the same units.
        penalty=max(Fraction(cost-d,k) for k,cost in enumerate(costs,1))
        assert penalty > 0
        budgets.append(ceil(Fraction(1275*(150*p-d-s),penalty))-1)
    print('Per-band square budgets:',budgets,flush=True)
    print('Uniform square budget:',min(budgets),flush=True)
    lean=(HERE.parent/'SquareBudget.lean').read_text()
    for name,expected in zip(('pricesLow','pricesHigh'),tables):
        match=re.search(r'def '+name+r' : List Nat := \[([^\]]+)\]',lean)
        if not match or list(map(int,match[1].split(','))) != expected:
            raise ArithmeticError("regional prices differ from Lean literals")
    if min(budgets)!=113:
        raise ArithmeticError("uniform 113-square threshold changed")

if __name__=='__main__':
    main()
