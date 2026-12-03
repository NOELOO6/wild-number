"""Check a K52 short-cycle budget even when every vertex lies on a square."""
import argparse
import gzip
import json
import os
import subprocess
import tempfile
from fractions import Fraction
from math import ceil, comb
from pathlib import Path

from verify_distinct_sockets import HERE, UNIT, ABSORPTION, make_tables, make_prices
from verify_hamiltonian import elementary
from verify_hubs import fit_plane
from verify import coefficients, table, upper
from cut_transfer import rooted, partitions
from socket_pair_moment import price_function

PAIR_COUNT = comb(51, 2)

def band_prices(caps):
    def cap(h, q):
        return min(caps[h, q], caps[0, q-h])
    evaluate = price_function(26, cap, 10**9)
    by_charge = {}
    for cycle in rooted(26):
        charge = cycle.count(2) + cycle[1:].count(3)
        key = (cycle[0] == 2, charge)
        cells = evaluate(cycle)
        cost = sum(min(v, cells[b,a,i,s,r]) for (a,b,i,r,s), v in cells.items())
        by_charge[key] = max(by_charge.get(key, 0), cost)
    base = by_charge[False, 0]
    slope = max(Fraction(v - base, k) for (hit, k), v in by_charge.items() if k and not hit)
    slope = max(slope, 0)
    premium = max([v - base - slope*k for (hit, k), v in by_charge.items() if hit] + [0])
    scale = Fraction(UNIT * PAIR_COUNT, 10**18 * comb(51,9) * partitions(42))
    return [ceil(scale*v) for v in (base, slope, premium)] + [ceil(UNIT*elementary(cap))]

def write_rules(dirs, lo, hi, bank_path):
    candidates = json.load(gzip.open(HERE/"distinct-socket-prices.json.gz"))
    candidates["planes"] = {}
    prior = json.load(gzip.open(HERE/'near-component-prices.json.gz'))['51']
    bank = json.load(gzip.open(HERE/'hamiltonian-hub-prices.json.gz'))
    for h, direction, idx, filename in ((9,'forward',2,'long-bounds.txt'), (0,'reverse',5,'reverse-bounds.txt')):
        os.chdir(dirs[h])
        table.cache_clear()
        upper.cache_clear()
        values = coefficients(51, lo, hi, prior[idx]['rules'], bank[direction],
                              hub=direction, cancellation=Fraction(0), marks=3)
        original=' '.join(map(str, [lo,hi,*values]))+'\n'
        if bank_path.exists():
            with gzip.open(bank_path, 'rt') as source:
                saved=json.load(source)
            trial=make_prices(dirs[h],lo,hi,h,saved,False)
        else:
            trial=make_prices(dirs[h],lo,hi,h,candidates,True)
        (dirs[9]/filename).write_text(original+trial)
    if not bank_path.exists():
        with gzip.open(bank_path, 'wt') as out:
            json.dump(candidates,out,separators=(',',':'))

def six_rules(dirs, avoid, lo, hi, certificate):
    target=dirs[9].parent/'6'
    target.mkdir()
    (target/'region-prices.txt').write_bytes((dirs[9]/'region-prices.txt').read_bytes())
    for q in range(3,52,3):
        with (target/f'root-{q}.txt').open('w') as fp:
            subprocess.run([str(avoid),'51','1',str(q),'--design',str(lo),str(hi),str(min(6,q))],
                           stdout=fp,check=True)
    previous=json.load(gzip.open(HERE/'near-component-prices.json.gz'))['51']
    distinct=json.load(gzip.open(HERE/'distinct-socket-prices.json.gz'))
    rules=[distinct['rule']]+[r['rules'] for i,r in enumerate(previous) if i in (2,5) or r['lo']<=hi and lo<=r['hi']]
    training=not certificate.exists()
    bank={} if training else json.load(gzip.open(certificate))
    for h,direction in ((6,'forward'), (0,'reverse')):
        os.chdir(target if h else dirs[0])
        table.cache_clear()
        upper.cache_clear()
        keys=[key for key in previous[0]['dual']]
        lines=[]
        for i,rule in enumerate(rules):
            key=f'{h}-{i}'
            if training:
                stored={}
                def fitting(mode):
                    def fitting_plane(*args):
                        plane=fit_plane(*args)
                        stored[mode]=list(map(str,plane))
                        return plane
                    return fitting_plane
                dual={mode:fitting(mode) for mode in keys}
                bank[key]=stored
            else:
                dual=bank[key]
            values=coefficients(51,lo,hi,rule,dual,hub=direction,marks=2)
            lines.append(' '.join(map(str,[lo,hi,*values])))
        (target/f'p6-{direction}.txt').write_text('\n'.join(lines)+'\n')
    if training:
        with gzip.open(certificate,'wt') as out:
            json.dump(bank,out,separators=(',',':'))

def verify(directory, lower, higher, budget, output):
    # A root minimizing its square count has q <= Q4 / 13. At that root,
    # 1275 - m <= q <= floor(3(1275 - m)/2), hence D <= Q6 <= budget-13q.
    roots = min(budget//13, 3*(1275-lower)//2)
    dup = budget - 13*(1275-higher)
    xmin = (114*lower-22*1275+1)//2
    xmax = 114*higher-22*1275 + 10*dup
    checker, avoid = directory/'bounds', directory/'avoid'
    joint = directory/'mixed'
    for name, exe in ((HERE/'rooted_socket_bounds.cpp', checker), (HERE/'minimum_socket_bounds.cpp',joint), (ABSORPTION/'avoidance.cpp', avoid)):
        subprocess.run([os.environ.get('CXX','c++'), '-O2', '-std=c++20', '-fsanitize=undefined',
                        '-fno-sanitize-recover=all', str(name), '-o', str(exe)],check=True)
    dirs=make_tables(directory,avoid,lower,higher)
    write_rules(dirs,lower,higher,output.with_suffix(".json.gz"))
    six_rules(dirs,avoid,lower,higher,output.with_suffix(".six.json.gz"))
    def query(mode,h,a,b,goal=0):
        argv=[joint if mode=="mixed" else checker,mode,h,lower,higher,0,dup,a,b,goal]
        return subprocess.check_output(list(map(str,argv)), cwd=dirs[h],text=True)
    rows=[]
    for x in range(xmin, xmax+1, 1600):
        end=min(x+1599,xmax)
        caps={}
        for h in (0,1,2,5):
            for line in query('caps',h,x,end).splitlines():
                q,value=map(int,line.split())
                caps[h,q]=Fraction(value,UNIT)
        base,step,extra,same=band_prices(caps)
        upper_cost=PAIR_COUNT*(base+same) + budget*step + roots*extra
        goal=upper_cost//PAIR_COUNT+1
        p,cells,tests=map(int,query('mixed',9,x,end,goal).split())
        if p<goal:
            raise ArithmeticError('forest lower bound is below the required moment')
        rows.append((lower,higher,budget,roots,dup,x,end,p,base,step,extra,same))
        print(f'm={lower}..{higher}, X={x}..{end}, margin={PAIR_COUNT*p-upper_cost}, {tests} root tests',flush=True)
    output.write_text(''.join(' '.join(map(str,row))+'\n' for row in rows))
    os.chdir(HERE)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lower',type=int)
    parser.add_argument('higher',type=int)
    parser.add_argument('budget',type=int)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    if not (0<=args.budget<=1275 and 1275-args.budget//13<=args.lower<=args.higher<=1275):
        parser.error('m outside the possible interval for a minimum-square root')
    destination=args.output.resolve()
    with tempfile.TemporaryDirectory() as folder:
        verify(Path(folder),args.lower,args.higher,args.budget,destination)

if __name__=='__main__':
    main()
