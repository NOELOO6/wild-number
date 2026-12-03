"""Test prescribed and minimum-density K51 roots on the same exact frame box."""
import argparse
from fractions import Fraction as F
from math import ceil, comb
import gzip
import json
import os
from pathlib import Path
import subprocess
import tempfile

from scipy.optimize import linprog

from verify_joint_socket_bands import ABSORPTION, HERE, UNIT, fit_rules, make_tables, six_tables
from socket_price_transfer import support_bank, different_prices, overlap_credit
from distinct_socket_pairs import rooted_prices
from socket_cell_average import conditional_outside_prices
from verify_hamiltonian import elementary

PAIRS = 1275


def price(caps, bounds, classes, distinct, minimum, maximum_square=False, outside=None, facets=False):
    lo,hi,dl,dh,x,y = bounds
    def cap(h,q):
        return min(caps[h,q],caps[0,q-h])
    if distinct:
        cost_by_labels = rooted_prices(cap,outside)
        pair = F(comb(9,4),comb(51,4))*cap(5,47)-overlap_credit(cap)
    # c charges the root-square flag, a charges every alternating square,
    # and b charges each ordinary alternating six-cycle. The two signs of b
    # allow both possible endpoints of its incidence interval.
    types = [(k%2,k//2,j,v) for (k,j),v in classes.items()]
    roots = []
    for m in range(lo,hi+1):
        Q = 13*(3*(1275-m)//2) if minimum else 0
        # The termwise inequality 6C+5D+H<=2X holds for every proper coloring.
        chi = min(F(5*dh,2),7*PAIRS+3*(1275-m)//2,(2*y-5*dl-114*m+22*PAIRS)//6)
        clo=dl
        if facets:
            H=114*m-22*PAIRS
            chi=min(chi,(2*y-8*dl-H)//4,(22*y-190*dl-5*H)//12)
            clo=max(clo,-((4*y-46*dl-H)//6),-((23*y-233*dl-4*H)//3))
        if chi < clo:
            continue
        for n3 in {max(0,PAIRS-2*m),(PAIRS-m)//2}:
            n2=PAIRS-m-2*n3
            n1=m-n2-n3
            q=PAIRS-m+n3
            if maximum_square:
                Q=13*q
            charge=0
            if distinct:
                charge=(3825-6*n2-9*n3)*pair+sum(n*w for n,w in zip((n1,n2,n3),cost_by_labels))
            roots.append((F(q,PAIRS),F(Q,PAIRS),F(chi,PAIRS),F(clo,PAIRS),charge))
    if not roots:
        raise ArithmeticError('empty feasible region')
    matrix=[[-1,0,-r,-s,-k,k] for r,s,k,v in types]
    rhs=[-float(v) for r,s,k,v in types]
    for q,Q,C,D0,h in roots:
        matrix.append([0,-1,float(q),float(Q),float(C),-float(D0)])
        rhs.append(-float(h))
    res=linprog([1,1,0,0,0,0],A_ub=matrix,b_ub=rhs,
                bounds=[(None,None)]*3+[(0,None if minimum else 0),(0,None),(0,None)],method='highs')
    if not res.success:
        raise ArithmeticError(res.message)
    c,a,bplus,bminus=[F(float(z)).limit_denominator(100000000) for z in res.x[2:]]
    if a<0 or (not minimum and a) or min(bplus,bminus)<0:
        raise ArithmeticError('invalid slope')
    b=bplus-bminus
    base=max(v-c*r-a*s-b*k for r,s,k,v in types)
    extra=max(h+c*q+a*Q+max(b*C,b*D0) for q,Q,C,D0,h in roots)
    return ceil(UNIT*(base+extra)), list(map(str,(c,a,b)))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('lower',type=int)
    ap.add_argument('part',type=int)
    ap.add_argument('out',type=Path)
    ap.add_argument('--previous',type=Path)
    ap.add_argument('--group',type=int,default=0)
    ap.add_argument('--groups',type=int,default=1)
    ap.add_argument('--depth',type=int,default=6)
    ap.add_argument('--max-square',action='store_true',help='use a root maximizing its incident square count')
    ap.add_argument('--advanced',action='store_true')
    ap.add_argument('--both-roots',action='store_true')
    ap.add_argument('--wide',action='store_true',help='start with the entire assigned D and X range')
    ap.add_argument('--boxes',type=Path,help='explicit residual rectangles, one per line')
    arg=ap.parse_args()
    if not 0<=arg.group<arg.groups or not 0<=arg.depth<=14:
        ap.error('invalid subdivision controls')
    boxes=arg.boxes.resolve() if arg.boxes else None
    prev=arg.previous.resolve() if arg.previous else None
    lo,hi,j=arg.lower,arg.lower+24,arg.part
    if not (425<=lo<=hi<=1275 and 0<=j<4): raise ValueError('invalid band')
    outfile=arg.out.resolve()
    bank=json.load(gzip.open(HERE/'grouped-socket-prices.json.gz'))
    if prev:
        bank=json.load(gzip.open(prev.with_suffix('.json.gz')))
    else:
        bank['planes']={}
    maxd=7*PAIRS+min(PAIRS,3*(PAIRS-lo)//2)
    dl,dh=(maxd+1)*j//4,(maxd+1)*(j+1)//4-1
    H=114*lo-22*PAIRS
    xmin=10*dl+max((H+9)//10,(H-9*dl+1)//2)
    xmax=114*hi-22*PAIRS+10*dh
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        progs={}
        for key,src in [('mass',HERE/'joint_hub_bounds.cpp'),('caps',HERE/'rooted_socket_bounds.cpp'),
                        ('transfer',HERE/'accumulate_cycle_prices.cpp'),('avoid',ABSORPTION/'avoidance.cpp')]:
            progs[key]=work/key
            subprocess.run(['c++','-O2','-std=c++20','-DWILD_NUMBER_GROUPED_REGIONS',*(['-DWILD_NUMBER_SIX_FACETS'] if arg.advanced else []),'-fsanitize=undefined',
                            '-fno-sanitize-recover=all',str(src),'-o',str(progs[key])],check=True)
        dirs=make_tables(work,progs['avoid'],lo,hi)
        six_tables(dirs,progs['avoid'],lo,hi)
        fit_rules(dirs,lo,hi,bank,not prev)
        with gzip.open(outfile.with_suffix('.json.gz'),'wt') as out:
            json.dump(bank,out,separators=(',',':'))
        support=work/'supports.txt'
        masks=support_bank(support,by_squares=True)
        def check(bounds):
            def cmd(key,mode,h,tar):
                return list(map(str,[progs[key],mode,h,*bounds,tar]))
            caps={}
            for h in (0,1,2,5):
                for line in subprocess.check_output(cmd('caps','caps',h,0),cwd=dirs[h],text=True).splitlines():
                    q,v=map(int,line.split());caps[h,q]=F(v,UNIT)
            def cap(h,q):
                return min(caps[h,q],caps[0,q-h])
            same=ceil(UNIT*elementary(cap))
            outside=None
            if arg.advanced:
                by_count={}
                for line in subprocess.check_output(cmd('caps','caps-by-count',5,0),cwd=dirs[5],text=True).splitlines():
                    q,v,cost=map(int,line.split());by_count.setdefault(q,[]).append((v,F(cost,UNIT)))
                outside=conditional_outside_prices(bounds[0],cap,by_count)
            # The maximum-square root is fixed across all rectangles. For
            # exploratory residual shards optimize only for that one choice.
            choices={True:[]} if arg.advanced and not arg.both_roots else {False:[],True:[]}
            for distinct in (True, False):
                classes=different_prices(cap,progs['transfer'],support,masks,min_size=6 if distinct else 3,expected_outside=outside)
                for minimum in choices:
                    u,slopes=price(caps,bounds,classes,distinct,minimum,arg.max_square and minimum,outside,arg.advanced)
                    choices[minimum].append((u,distinct,slopes))
            for minimum,options in choices.items():
                u,distinct,slopes=min(options)
                if arg.wide:
                    a,b,d,e,x,y=bounds
                    missed=None
                    # Check corners before an expensive full-box lower bound.
                    for point_m in sorted({a,b},reverse=True):
                        H=114*point_m-22*PAIRS
                        for D in sorted({d,e}):
                            start=max(x,10*D+max((H+9)//10,(H-9*D+1)//2))
                            end=min(y,10*D+H)
                            if start>end: continue
                            for X in sorted({start,end}):
                                args=[progs['mass'],'joint','9',point_m,point_m,D,D,X,X,u+same+1]
                                trial=subprocess.run(list(map(str,args)),cwd=dirs[9],capture_output=True,text=True)
                                if trial.returncode==1 and trial.stderr.startswith('uncovered '):
                                    missed=[point_m,D,X]; break
                                trial.check_returncode()
                            if missed: break
                        if missed: break
                    if missed:
                        if minimum==list(choices)[-1]: return dict(bounds=bounds,failed=missed)
                        continue
                result=subprocess.run(cmd('mass','joint',9,u+same+1),cwd=dirs[9],capture_output=True,text=True)
                if result.returncode==0:
                    mass,cells,tests=map(int,result.stdout.split())
                    if mass<=u+same: raise ArithmeticError('insufficient margin')
                    row=dict(bounds=bounds,minimum=minimum,distinct=distinct,slopes=slopes,
                             upper=u,same=same,mass=mass,maximum_square=(arg.max_square and minimum),advanced=arg.advanced)
                    print('passed',bounds,minimum,distinct,mass-u-same,flush=True)
                    return row
                if not result.stderr.startswith('uncovered '):
                    raise ArithmeticError(result.stderr)
            nums=list(map(int,result.stderr.split()[1:]))
            print('inconclusive',bounds,nums,flush=True)
            return dict(bounds=bounds,failed=nums)
        with outfile.open('w') as out:
            def emit(row):
                print(json.dumps(row),file=out,flush=True)

            def refine(bounds,depth):
                a,b,d,e,x,y=bounds
                h=114*a-22*PAIRS
                x=max(x,10*d+max((h+9)//10,(h-9*d+1)//2))
                y=min(y,10*e+114*b-22*PAIRS)
                if x>y:
                    return
                row=check((a,b,d,e,x,y))
                if 'failed' not in row or depth==0 or (a,d,x)==(b,e,y):
                    emit(row)
                    return
                length,axis=max(((b-a)*280,0),((e-d)*9,1),(y-x,2))
                starts=[a,d,x]
                ends=[b,e,y]
                cut=(starts[axis]+ends[axis])//2
                for lower,upper in ((starts[axis],cut),(cut+1,ends[axis])):
                    left=starts.copy()
                    right=ends.copy()
                    left[axis],right[axis]=lower,upper
                    refine((left[0],right[0],left[1],right[1],left[2],right[2]),depth-1)

            if arg.wide:
                refine((lo,hi,dl,dh,xmin,xmax),arg.depth)
            elif boxes:
                for i,line in enumerate(boxes.read_text().splitlines()):
                    if i%arg.groups==arg.group:
                        refine(tuple(map(int,line.split())),arg.depth)
            elif prev:
                old=[json.loads(line) for line in prev.read_text().splitlines()]
                expected=[(lo,hi,dl,dh,x,min(x+6499,xmax)) for x in range(xmin,xmax+1,6500)]
                if [tuple(rec['bounds']) for rec in old]!=expected:
                    raise ArithmeticError('old boxes do not cover the original run')
                for i,row in enumerate(old):
                    if i%arg.groups!=arg.group: continue
                    if 'failed' not in row:
                        emit(row)
                    else:
                        refine(tuple(row['bounds']),arg.depth)
            else:
                for x in range(xmin,xmax+1,6500):
                    bounds=(lo,hi,dl,dh,x,min(x+6499,xmax))
                    row=check(bounds)
                    if 'failed' in row:
                        m,d,z=row['failed']
                        row['point']=check((m,m,d,d,z,z))
                    emit(row)
        os.chdir(HERE)

if __name__=='__main__':
    main()
