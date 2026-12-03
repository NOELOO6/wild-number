"""Verify K51 at a prescribed deletion with exactly one alternating square through it."""
import argparse
from fractions import Fraction
import gzip
import json
from math import ceil
import os
from pathlib import Path
import subprocess
import tempfile

from verify_short_spectra import HERE, UNIT, ABSORPTION, prepare
from verify_hamiltonian import elementary
from socket_cell_average import conditional_outside_prices
from socket_price_transfer import support_bank,different_prices,overlap_credit
from cycle_socket_moment import joint_cost

M=1274
H=114*M-22*1275
MAX_D=7*1275+1

def limits(d,e,mlo=M,mhi=M):
    h=114*mlo-22*1275
    return 10*d+max((h+9)//10,(h-9*d+1)//2),10*e+114*mhi-22*1275


def build_programs(work):
    programs={}
    for key,source in [('caps',HERE/'rooted_socket_bounds.cpp'),('mass',HERE/'joint_hub_bounds.cpp'),
                       ('transfer',HERE/'accumulate_cycle_prices.cpp'),('avoid',ABSORPTION/'avoidance.cpp')]:
        programs[key]=work/key
        subprocess.run([os.environ.get('CXX','c++'),'-O2','-std=c++20','-fsanitize=undefined',
                        '-fno-sanitize-recover=all','-DWILD_NUMBER_GROUPED_REGIONS',
                        str(source),'-o',str(programs[key])],check=True)
    return programs


def prepare_interval(work,programs,mlo,mhi):
    if not 1185<=mlo<=mhi<=1275:
        raise ValueError('the pinned proposals are indexed for the 1185 to 1275 rule family')
    bank=json.load(gzip.open(HERE/'short-spectra-prices.json.gz'))['1275-1275']
    # The rational dual proposals may be reused at a new density. prepare()
    # recomputes and checks every coefficient against its fresh design table.
    bank['nine']['planes']={k.replace('1275-1275',f'{mlo}-{mhi}'):v for k,v in bank['nine']['planes'].items()}
    return prepare(work,programs['avoid'],mlo,mhi,bank)


def make_work(work):
    programs=build_programs(work)
    dirs=prepare_interval(work,programs,M,M)
    support=work/'supports'
    return programs,dirs,support,support_bank(support)


def price(programs,dirs,support,masks,d,e,x,y,mlo=M,mhi=M):
    bounds=list(map(str,(mlo,mhi,d,e,x,y)))
    def run(mode,h):
        return subprocess.check_output([programs['caps'],mode,str(h),*bounds,'0'],cwd=dirs[h],text=True)
    data={}
    for h in (0,1,2,5):
        for line in run('caps',h).splitlines():
            q,v=map(int,line.split());data[h,q]=Fraction(v,UNIT)
    def cap(h,q):
        return min(data[h,q],data[0,q-h])
    by={}
    for line in run('caps-by-count',5).splitlines():
        q,v,c=map(int,line.split());by.setdefault(q,[]).append((v,Fraction(c,UNIT)))
    average=conditional_outside_prices(mlo,cap,by)
    prices=different_prices(cap,programs['transfer'],support,masks,expected_outside=average)
    two=ceil(UNIT*joint_cost(mlo,mhi,d,e,cap,prices,overlap_credit(cap),average))
    one=ceil(UNIT*elementary(cap))
    return one,two


def test(config,box,seconds,mlo=M,mhi=M):
    programs,dirs,support,masks=config
    d,e,x,y=box
    one,two=price(programs,dirs,support,masks,d,e,x,y,mlo,mhi)
    cmd=[programs['mass'],'joint','9',*map(str,(mlo,mhi,d,e,x,y,one+two+1))]
    try:
        p=subprocess.run(cmd,cwd=dirs[9],capture_output=True,text=True,timeout=seconds)
    except subprocess.TimeoutExpired:
        return None
    if p.returncode==1 and p.stderr.startswith('uncovered '):
        return None
    p.check_returncode()
    mass,cells,tests=map(int,p.stdout.split())
    if mass<=one+two or min(cells,tests)<=0:
        raise ArithmeticError('invalid arithmetic receipt')
    return (*box,mass,one,two)


def full_cover(rows,start,end,mlo=M,mhi=M):
    cuts=sorted({start,end+1}|{min(end+1,max(start,k)) for d,e,*_ in rows for k in (d,e+1)})
    for d,after in zip(cuts,cuts[1:]):
        e=after-1
        first,last=limits(d,e,mlo,mhi)
        for x,y in sorted((row[2],row[3]) for row in rows if row[0]<=d and e<=row[1]):
            if x<=first:first=max(first,y+1)
        if first<=last:
            raise ArithmeticError(f'missing D={d}..{e} X={first}')


def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--min-d',type=int,default=0)
    arg.add_argument('--max-d',type=int,default=MAX_D)
    arg.add_argument('--search',type=Path,help='write searched receipts (and .pending if incomplete)')
    arg.add_argument('--seconds',type=int,default=120)
    arg.add_argument('--depth',type=int,default=15)
    args=arg.parse_args()
    a,b=args.min_d,args.max_d
    if not 0<=a<=b<=MAX_D:arg.error('invalid excess range')
    target=(args.search or HERE/'one-root-square-margins.txt').resolve()
    rows=[];pending=[]
    with tempfile.TemporaryDirectory() as tmp:
        config=make_work(Path(tmp))
        def save():
            target.write_text(''.join(' '.join(map(str,row))+'\n'for row in rows))
            target.with_suffix('.pending').write_text(''.join(' '.join(map(str,row))+'\n'for row in pending))
        def visit(d,e,x,y,depth):
            lo,hi=limits(d,e);x=max(lo,x);y=min(hi,y)
            if x>y:return
            box=d,e,x,y
            got=test(config,box,args.seconds)
            if got:
                print('pass',*got,flush=True)
                rows.append(got);save();return
            if depth>=args.depth or (d==e and x==y):
                pending.append(box);save();return
            if d<e and (e-d)*12>=y-x:
                mid=(d+e)//2
                visit(d,mid,x,y,depth+1);visit(mid+1,e,x,y,depth+1)
            else:
                mid=(x+y)//2
                visit(d,e,x,mid,depth+1);visit(d,e,mid+1,y,depth+1)
        if args.search:
            visit(a,b,*limits(a,b),0)
        else:
            rows=[tuple(map(int,r.split())) for r in target.read_text().splitlines()]
            for row in rows:
                if test(config,row[:4],args.seconds)!=row:
                    raise ArithmeticError(f'receipt mismatch for {row[:4]}')
        os.chdir(HERE)
    if pending:
        raise ArithmeticError(f'{len(pending)} rectangles uncovered')
    full_cover(rows,a,b)
    print(f'Complete D={a}..{b} in {len(rows)} rectangles')

if __name__=='__main__':
    main()
