"""Replay both K52 short-cycle certificates with rational price proposals."""
import argparse
from fractions import Fraction
import gzip
import json
from math import ceil, comb
import os
from pathlib import Path
import subprocess
import tempfile

from verify import coefficients, table, upper
from verify_distinct_sockets import ABSORPTION, HERE, UNIT, make_prices, make_tables
from verify_hamiltonian import elementary
from cut_transfer import rooted, partitions
from socket_pair_moment import price_function

PAIRS = comb(51, 2)
SCALE = Fraction(UNIT*PAIRS, 10**18*comb(51,9)*partitions(42))
MINIMUM = [(1256,1260), (1261,1265), (1266,1270), (1271,1275)]
MAXIMAL = [(0,31),(32,127),(128,511),(512,1151),(1152,2231),(2232,4462),(4463,6693),(6694,8925)]
SQUAREFREE = [(0,2231), (2232,4462), (4463,6693), (6694,8925)]


def price_caps(caps, family, dlo, dhi):
    def cap(h, q):
        return min(caps[h,q], caps[0,q-h])
    evaluate = price_function(26, cap, 10**9)
    peaks = {}
    types = 0
    for cycle in rooted(26):
        if (family == 'squarefree' and 2 in cycle) or (family == 'maximal' and cycle[0] == 2):
            continue
        types += 1
        cells = evaluate(cycle)
        score = sum(min(v,cells[b,a,i,s,r]) for (a,b,i,r,s),v in cells.items())
        six = cycle[1:].count(3)
        key = (cycle[0] == 2, cycle.count(2)+six) if family == 'minimum' else six
        peaks[key] = max(peaks.get(key,0), score)
    one = ceil(UNIT*elementary(cap))
    if family == 'minimum':
        if types != 1575:
            raise ArithmeticError('incomplete alternating-cycle classification')
        base = peaks[False,0]
        slope = max([Fraction(v-base,k) for (flag,k),v in peaks.items() if k and not flag]+[0])
        premium = max([v-base-slope*k for (flag,k),v in peaks.items() if flag]+[0])
        return tuple(ceil(SCALE*p) for p in (base,slope,premium))+(one,)
    if types != (1255 if family == 'maximal' else 463):
        raise ArithmeticError('incomplete rooted cycle classification')
    if set(peaks) != set(range(8)):
        raise ArithmeticError('missing ordinary six-cycle frequency')
    lower = Fraction(dlo,PAIRS)
    higher = min(Fraction(5*dhi,2*PAIRS),max(peaks))
    slopes = {Fraction(0)} | {Fraction(v-w,k-j) for k,v in peaks.items() for j,w in peaks.items() if j!=k}
    def support(slope):
        return max(v-slope*k for k,v in peaks.items())+max(slope*lower,slope*higher)
    return ceil(SCALE*min(map(support,slopes))),one


def prepare(work, avoid, lo, hi, bank):
    dirs = make_tables(work,avoid,lo,hi)
    dirs[6] = work/'6'
    dirs[6].mkdir()
    (dirs[6]/'region-prices.txt').write_bytes((dirs[9]/'region-prices.txt').read_bytes())
    for q in range(3,52,3):
        with (dirs[6]/f'root-{q}.txt').open('w') as out:
            subprocess.run([str(avoid),'51','1',str(q),'--design',str(lo),str(hi),str(min(q,6))],stdout=out,check=True)
    prior = json.load(gzip.open(HERE/'near-component-prices.json.gz'))['51']
    ham = json.load(gzip.open(HERE/'hamiltonian-hub-prices.json.gz'))
    nine = bank['nine']
    six_rules = [nine['rule']]+[r['rules'] for i,r in enumerate(prior) if i in (2,5) or r['lo']<=hi and lo<=r['hi']]
    def line(values):
        return ' '.join(map(str,[lo,hi,*values]))+'\n'
    for h,direction,idx,filename in ((9,'forward',2,'long-bounds.txt'),(0,'reverse',5,'reverse-bounds.txt')):
        os.chdir(dirs[h])
        table.cache_clear()
        upper.cache_clear()
        values=coefficients(51,lo,hi,prior[idx]['rules'],ham[direction],hub=direction,marks=3)
        (dirs[9]/filename).write_text(line(values)+make_prices(dirs[h],lo,hi,h,nine,False))
    for h,direction in ((6,'forward'), (0,'reverse')):
        os.chdir(dirs[h])
        table.cache_clear()
        upper.cache_clear()
        rows=[]
        for i,rule in enumerate(six_rules):
            dual=bank['six'][f'{h}-{i}']
            rows.append(line(coefficients(51,lo,hi,rule,dual,hub=direction,marks=2)))
        (dirs[6]/f'p6-{direction}.txt').write_text(''.join(rows))
    return dirs


def replay(family, band, work, bound, joint, avoid, bank, received):
    if family == 'minimum':
        lo,hi=band
        roots=min(19,3*(1275-lo)//2)
        dlo,dhi=0,250-13*(1275-hi)
        xmin,xmax=(114*lo-22*1275+1)//2,114*hi-22*1275+10*dhi
        width=1600
    else:
        lo=hi=1275
        dlo,dhi=band
        xmin=10*dlo+max(11730,(117300-9*dlo+1)//2)
        xmax=117300+10*dhi
        width=5000
    dirs=prepare(work,avoid,lo,hi,bank[f'{lo}-{hi}'])
    rows=[]
    if family == 'maximal':
        boxes = [row[:4] for row in received]
    else:
        boxes = [(dlo,dhi,x,min(x+width-1,xmax)) for x in range(xmin,xmax+1,width)]
    for dlo,dhi,x,end in boxes:
        def query(mode,h,goal=0):
            cmd=[joint if mode=='joint' else bound,mode,h,lo,hi,dlo,dhi,x,end,goal]
            return subprocess.check_output(list(map(str,cmd)),cwd=dirs[h],text=True)
        caps={}
        for h in (0,1,2,5):
            for line in query('caps',h).splitlines():
                q,num=map(int,line.split())
                caps[h,q]=Fraction(num,UNIT)
        costs=price_caps(caps,family,dlo,dhi)
        if family=='minimum':
            base,slope,premium,same=costs
            required=(PAIRS*(base+same)+250*slope+roots*premium)//PAIRS+1
            ids=(lo,hi,250,roots,dhi,x,end)
        else:
            required=sum(costs)+1
            ids=(dlo,dhi,x,end)
        value,_,_=map(int,query('joint',9,required).split())
        if value<required:
            raise ArithmeticError(f'negative moment margin at {ids}')
        rows.append((*ids,value,*costs))
    os.chdir(HERE)
    return rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family',choices=['minimum','squarefree','maximal'])
    parser.add_argument('--start',type=int,help='replay only the band starting with this value')
    args=parser.parse_args()
    bands={'minimum':MINIMUM,'squarefree':SQUAREFREE,'maximal':MAXIMAL}[args.family]
    if args.start is not None:
        bands=[b for b in bands if b[0]==args.start]
        if not bands:
            parser.error('unknown certificate band')
    bank=json.load(gzip.open(HERE/'short-spectra-prices.json.gz'))
    receipt=[tuple(map(int,l.split())) for l in (HERE/f'{args.family}-root-margins.txt').read_text().splitlines()]
    with tempfile.TemporaryDirectory() as directory:
        temp=Path(directory)
        bound,joint,avoid=[temp/k for k in ('bound','joint','avoid')]
        for src,exe in ((HERE/'rooted_socket_bounds.cpp',bound),(HERE/'joint_hub_bounds.cpp',joint),
                        (ABSORPTION/'avoidance.cpp',avoid)):
            subprocess.run([os.environ.get('CXX','c++'),'-O2','-std=c++20','-fsanitize=undefined',
                            '-fno-sanitize-recover=all',str(src),'-o',str(exe)],check=True)
        for band in bands:
            work=temp/str(band[0])
            work.mkdir()
            expected=[r for r in receipt if (band[0]<=r[0]<=r[1]<=band[1] if args.family=='maximal' else r[0]==band[0])]
            if not expected:
                raise ArithmeticError(f'empty band {band}')
            rows=replay(args.family,band,work,bound,joint,avoid,bank,expected)
            if rows!=expected:
                raise ArithmeticError(f'interval receipt mismatch for {band}')
            print(f'{args.family} {band}: all {len(rows)} certificate rows matched',flush=True)

if __name__=='__main__':
    main()
