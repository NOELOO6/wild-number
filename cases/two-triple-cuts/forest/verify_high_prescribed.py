"""Search or replay complete prescribed-root K51 bands using averaged socket prices."""
import argparse
import os
from pathlib import Path
import tempfile

from verify_one_root_square import (HERE,build_programs,prepare_interval,support_bank,
                                    full_cover,limits,test)


def subrange(lo,hi,part,parts):
    return lo+(hi-lo+1)*part//parts,lo+(hi-lo+1)*(part+1)//parts-1


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('lower',type=int)
    ap.add_argument('upper',type=int)
    ap.add_argument('--d-part',type=int,default=0)
    ap.add_argument('--d-parts',type=int,default=1)
    ap.add_argument('--search',type=Path)
    ap.add_argument('--table',type=Path,default=HERE/'high-prescribed-margins.txt')
    ap.add_argument('--seconds',type=int,default=90)
    ap.add_argument('--depth',type=int,default=14)
    arg=ap.parse_args()
    a,b=arg.lower,arg.upper
    if not 1185<=a<=b<=1275 or not 0<=arg.d_part<arg.d_parts:
        ap.error('invalid interval or shard')
    start,stop=subrange(0,7*1275+3*(1275-a)//2,arg.d_part,arg.d_parts)
    output=arg.search.resolve() if arg.search else None
    table=arg.table.resolve()
    rows=[];pending=[]
    def save():
        if output:
            output.write_text(''.join(' '.join(map(str,(a,b,*r)))+'\n' for r in rows))
            output.with_suffix('.pending').write_text(''.join(' '.join(map(str,(a,b,*r)))+'\n' for r in pending))
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        pg=build_programs(work)
        dirs=prepare_interval(work,pg,a,b)
        support=work/'supports'
        config=pg,dirs,support,support_bank(support)
        def search(d,e,x,y,depth):
            minx,maxx=limits(d,e,a,b);x=max(x,minx);y=min(y,maxx)
            if x>y:return
            box=d,e,x,y
            row=test(config,box,arg.seconds,a,b)
            if row:
                rows.append(row);save()
                print('pass',a,b,*row,flush=True)
                return
            if depth>=arg.depth or d==e and x==y:
                pending.append(box);save();return
            if d<e and (e-d)*12>=y-x:
                mid=(d+e)//2
                search(d,mid,x,y,depth+1);search(mid+1,e,x,y,depth+1)
            else:
                mid=(x+y)//2
                search(d,e,x,mid,depth+1);search(d,e,mid+1,y,depth+1)
        if output:
            search(start,stop,*limits(start,stop,a,b),0)
        else:
            for line in table.read_text().splitlines():
                lo,hi,*entry=map(int,line.split())
                if (lo,hi)!=(a,b):continue
                row=tuple(entry)
                if test(config,row[:4],arg.seconds,a,b)!=row:
                    raise ArithmeticError(f'receipt mismatch {line}')
                rows.append(row)
        os.chdir(HERE)
    if pending:
        raise ArithmeticError(f'{len(pending)} missing rectangles')
    full_cover(rows,start,stop,a,b)
    print(f'Complete m={a}…{b}, D={start}…{stop}, {len(rows)} rectangles.',flush=True)

if __name__=='__main__':main()
