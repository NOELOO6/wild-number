"""Price all square-free pairs on a deletion with unrestricted ordinary six-cycles."""
import argparse
from fractions import Fraction
from math import ceil, comb
import os
import re
from pathlib import Path
import subprocess
import tempfile

from verify_root_cycles import HERE, ABSORPTION, PAIR_COUNT, UNIT, make_tables, write_rules, six_rules
from verify_hamiltonian import elementary
from cut_transfer import rooted, partitions
from socket_pair_moment import price_function


def mean_price(caps, dlo, dhi, ordinary_squares):
    def cap(h, q):
        return min(caps[h, q], caps[0,q-h])
    evaluate=price_function(26,cap,10**9)
    peaks={}
    for cycle in rooted(26):
        if cycle[0]==2 or (not ordinary_squares and 2 in cycle[1:]):
            continue
        cells=evaluate(cycle)
        price=sum(min(v,cells[b,a,i,s,r]) for (a,b,i,r,s),v in cells.items())
        k=cycle[1:].count(3)
        peaks[k]=max(peaks.get(k,0),price)
    scale=Fraction(PAIR_COUNT,10**18*comb(51,9)*partitions(42))
    # Every extra six-set label generates between 1 and 5/2 ordinary six-cycles.
    lower=Fraction(dlo,PAIR_COUNT)
    higher=min(Fraction(5*dhi,2*PAIR_COUNT),max(peaks))
    slopes={Fraction(0)}|{Fraction(v-w,k-j) for k,v in peaks.items() for j,w in peaks.items() if k!=j}
    def support(slope):
        intercept=max(v-slope*k for k,v in peaks.items())
        return intercept+max(slope*lower,slope*higher)
    return ceil(UNIT*scale*min(map(support,slopes))),ceil(UNIT*elementary(cap))


def verify(work, dlo, dhi, out, ordinary_squares):
    bound, mixed, avoid=[work/k for k in ('bound','mixed','avoid')]
    for source,exe in ((HERE/'rooted_socket_bounds.cpp',bound),(HERE/'minimum_socket_bounds.cpp',mixed),
                       (ABSORPTION/'avoidance.cpp',avoid)):
        subprocess.run([os.environ.get('CXX','c++'),'-O2','-std=c++20','-fsanitize=undefined',
                        '-fno-sanitize-recover=all',str(source),'-o',str(exe)],check=True)
    dirs=make_tables(work,avoid,1275,1275)
    write_rules(dirs,1275,1275,out.with_suffix('.json.gz'))
    six_rules(dirs,avoid,1275,1275,out.with_suffix('.six.json.gz'))
    H=117300
    xmin=10*dlo+max((H+9)//10,(H-9*dlo+1)//2)
    xmax=H+10*dhi
    rows=[]
    def cell(dl, dh, x, end, probe=False):
        x=max(x,10*dl+max(11730,(117300-9*dl+1)//2))
        end=min(end,117300+10*dh)
        if x>end:
            return
        def args(mode,h,goal):
            return list(map(str,[mixed if mode=='mixed' else bound,mode,h,1275,1275,dl,dh,x,end,goal]))
        caps={}
        for h in (0,1,2,5):
            lines=subprocess.check_output(args('caps',h,0),cwd=dirs[h],text=True)
            for line in lines.splitlines():
                q,p=map(int,line.split())
                caps[h,q]=Fraction(p,UNIT)
        price,same=mean_price(caps,dl,dh,ordinary_squares)
        target=price+same+1
        result=subprocess.run(args('mixed',9,target),cwd=dirs[9],text=True,capture_output=True)
        if result.returncode==0:
            p,cells,tests=map(int,result.stdout.split())
            if p<target: raise ArithmeticError('invalid successful lower bound')
            if not probe:
                rows.append((dl,dh,x,end,p,price,same))
                print(f'D={dl}..{dh} X={x}..{end} margin={p-price-same} tests={tests}',flush=True)
            return
        failed=re.search(r'uncovered 1275 (\d+) (\d+)',result.stderr)
        if not failed or (dh==dl and end==x):
            raise ArithmeticError(f'failed cell {dl}..{dh} {x}..{end} '+result.stderr)
        fd,fx=map(int,failed.groups())
        if not(dl<=fd<=dh and x<=fx<=end):
            raise ArithmeticError('invalid witness from interval checker')
        cell(fd,fd,fx,fx,True)
        if dh>dl and 20*(dh-dl)>end-x:
            mid=(dl+dh)//2
            cell(dl,mid,x,end)
            cell(mid+1,dh,x,end)
        else:
            mid=(x+end)//2
            cell(dl,dh,x,mid)
            cell(dl,dh,mid+1,end)
    for x in range(xmin,xmax+1,5000):
        cell(dlo,dhi,x,min(x+4999,xmax))
    out.write_text(''.join(' '.join(map(str,row))+'\n' for row in rows))
    os.chdir(HERE)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lower',type=int)
    parser.add_argument('higher',type=int)
    parser.add_argument('output',type=Path)
    parser.add_argument('--ordinary-squares',action='store_true')
    args=parser.parse_args()
    if not 0<=args.lower<=args.higher<=7*PAIR_COUNT:
        parser.error('duplicate-label interval outside the square-free bound')
    with tempfile.TemporaryDirectory() as temp:
        verify(Path(temp),args.lower,args.higher,args.output.resolve(),args.ordinary_squares)
