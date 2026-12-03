"""Search a shard of a K51 interval using the exact two-frame moment bounds."""
import argparse
from fractions import Fraction
import gzip
import json
from math import ceil
import os
from pathlib import Path
import subprocess
import tempfile

from verify_joint_socket_bands import (
    HERE, UNIT, ABSORPTION, different_prices, elementary, fit_rules, joint_cost,
    make_tables, overlap_credit, six_tables, support_bank,
)


from socket_cell_average import conditional_outside_prices


def feasible_x(lo, hi, d, e):
    h = 114 * lo - 22 * 1275
    return 10*d + max((h+9)//10, (h-9*d+1)//2), 10*e + 114*hi - 22*1275


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lo", type=int)
    parser.add_argument("hi", type=int)
    parser.add_argument("--shard", type=int, default=0)
    parser.add_argument("--shards", type=int, default=1)
    parser.add_argument("--averaged",action="store_true",help="use conditional expected rooted counts in the outside cell")
    parser.add_argument("--boxes", type=Path, help="replay listed six-integer boxes")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--bank", type=Path, help="reuse a fitted bank for this interval")
    parser.add_argument("--seconds", type=int, default=120, help="mass-check limit before subdividing")
    parser.add_argument("--depth", type=int, default=13)
    args = parser.parse_args()
    lo,hi=args.lo,args.hi
    if not 425<=lo<=hi<=1275 or not 0<=args.shard<args.shards:
        parser.error("invalid interval or shard")
    out=args.out.resolve()
    out.mkdir(exist_ok=True,parents=True)
    replay=args.boxes.resolve() if args.boxes else None
    bank=json.load(gzip.open(args.bank or HERE/"grouped-socket-prices.json.gz"))
    if not args.bank:
        bank["planes"]={}
    passed=[]
    pending=[]

    def save():
        (out/"margins.txt").write_text("".join(" ".join(map(str,r))+"\n" for r in passed))
        (out/"boxes.txt").write_text("".join(" ".join(map(str,r[:6]))+"\n" for r in passed))
        (out/"pending.txt").write_text("".join(" ".join(map(str,r))+"\n" for r in pending))

    with tempfile.TemporaryDirectory() as folder:
        work=Path(folder)
        cxx=os.environ.get("CXX","c++")
        programs={}
        for name,src in (("mass",HERE/"joint_hub_bounds.cpp"),
                         ("caps",HERE/"rooted_socket_bounds.cpp"),
                         ("transfer",HERE/"accumulate_cycle_prices.cpp"),
                         ("avoid",ABSORPTION/"avoidance.cpp")):
            exe=work/name
            flags=["-DWILD_NUMBER_GROUPED_REGIONS"] if name in ("caps","mass") else []
            subprocess.run([cxx,"-O2","-std=c++20","-fsanitize=undefined",
                            "-fno-sanitize-recover=all",*flags,src,"-o",exe],check=True)
            programs[name]=exe
        types=work/"supports"
        masks=support_bank(types)
        folders=make_tables(work,programs["avoid"],lo,hi)
        six_tables(folders,programs["avoid"],lo,hi)
        fit_rules(folders,lo,hi,bank,train=not args.bank)
        with gzip.open(out/"prices.json.gz","wt")as fp:
            json.dump(bank,fp,separators=(",",":"))

        def mass(bounds,target,seconds):
            cmd=[programs["mass"],"joint","9",*map(str,bounds),str(target)]
            try:
                p=subprocess.run(cmd,cwd=folders[9],text=True,capture_output=True,timeout=seconds)
            except subprocess.TimeoutExpired:
                return None
            if p.returncode==1 and p.stderr.startswith("uncovered "):
                return None
            p.check_returncode()
            result=tuple(map(int,p.stdout.split()))
            if len(result)!=3 or result[0]<target:
                raise ArithmeticError("bad mass output")
            return result

        def check(bounds):
            cs={}
            for h in (0,1,2,5):
                cmd=[programs["caps"],"caps",str(h),*map(str,bounds),"0"]
                for line in subprocess.check_output(cmd,cwd=folders[h],text=True).splitlines():
                    q,v=map(int,line.split())
                    cs[h,q]=Fraction(v,UNIT)
            def cap(h,q):
                return min(cs[h,q],cs[0,q-h])
            outside=None
            if args.averaged:
                counts={}
                cmd=[programs["caps"],"caps-by-count","5",*map(str,bounds),"0"]
                for line in subprocess.check_output(cmd,cwd=folders[5],text=True).splitlines():
                    q,v,c=map(int,line.split())
                    counts.setdefault(q,[]).append((v,Fraction(c,UNIT)))
                outside=conditional_outside_prices(lo,cap,counts)
            prices=different_prices(cap,programs["transfer"],types,masks,expected_outside=outside)
            same=ceil(UNIT*elementary(cap))
            two=ceil(UNIT*joint_cost(lo,hi,*bounds[2:4],cap,prices,overlap_credit(cap),outside))
            target=same+two+1
            a,b,d,e,x,y=bounds
            if not replay:
                for m in sorted({a,b},reverse=True):
                    for D in sorted({d,e,(d+e)//2}):
                        xl,xh=feasible_x(m,m,D,D)
                        low,high=max(x,xl),min(y,xh)
                        if low<=high:
                            for X in {low,high}:
                                if not mass((m,m,D,D,X,X),target,30):
                                    return False
            result=mass(bounds,target,args.seconds)
            if result:
                p,c,t=result
                passed.append((*bounds,p,same,two))
                print("pass",*bounds,p,same,two,"cells",c,"tests",t,flush=True)
                save()
                return True
            return False

        def visit(d,e,x,y,depth=0):
            lower,upper=feasible_x(lo,hi,d,e)
            x,y=max(lower,x),min(upper,y)
            if x>y:
                return
            bounds=(lo,hi,d,e,x,y)
            if check(bounds):
                return
            if replay or depth>=args.depth or (d==e and x==y):
                print("uncovered",*bounds,flush=True)
                pending.append(bounds)
                save()
                return
            if (d<e and (e-d)*22>y-x) or x==y:
                mid=(d+e)//2
                visit(d,mid,x,y,depth+1)
                visit(mid+1,e,x,y,depth+1)
            else:
                mid=(x+y)//2
                visit(d,e,x,mid,depth+1)
                visit(d,e,mid+1,y,depth+1)

        if replay:
            rows=[tuple(map(int,line.split())) for line in replay.read_text().splitlines()]
            for i,row in enumerate(rows):
                if row[:2]!=(lo,hi):
                    raise ValueError("replay file has a different m band")
                if i%args.shards==args.shard:
                    visit(*row[2:])
        else:
            maxD=7*1275+min(1275,3*(1275-lo)//2)
            d=(maxD+1)*args.shard//args.shards
            e=(maxD+1)*(args.shard+1)//args.shards-1
            if d<=e:
                visit(d,e,*feasible_x(lo,hi,d,e))
        save()
    print("shard",args.shard,"certified boxes",len(passed),"uncovered",len(pending),flush=True)
    return int(bool(pending))


if __name__=="__main__":
    raise SystemExit(main())
