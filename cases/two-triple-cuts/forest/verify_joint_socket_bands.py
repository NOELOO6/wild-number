"""Certify the two-mass shared-pair moment over a union of integer parameter boxes."""
import argparse
from copy import deepcopy
from fractions import Fraction
import gzip
import json
from math import ceil
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from cycle_socket_moment import exterior_classes,joint_cost
from socket_price_transfer import support_bank,different_prices,overlap_credit
from component_profiles import ABSORPTION
from verify import coefficients,table,upper
from verify_distinct_sockets import HERE,UNIT,make_tables
from verify_hamiltonian import elementary
from verify_hubs import fit_plane

def check_cover(boxes, first=926):
    bands=sorted(set((a,b) for a,b,*rest in boxes))
    next_m=first
    for a,b in bands:
        if a!=next_m or a>b:
            raise ValueError("gap in m")
        next_m=b+1
        region=[(d,e,x,y) for aa,bb,d,e,x,y in boxes if (aa,bb)==(a,b)]
        max_d=7*1275+min(1275,3*(1275-a)//2)
        endpoints=sorted({0,max_d+1}|{d for d,e,x,y in region}|{e+1 for d,e,x,y in region})
        if endpoints[0]!=0 or endpoints[-1]!=max_d+1:
            raise ValueError("invalid duplicate bounds")
        h=114*a-22*1275
        for dl,end in zip(endpoints,endpoints[1:]):
            dh=end-1
            lo=10*dl+max((h+9)//10,(h-9*dl+1)//2)
            hi=10*dh+114*b-22*1275
            uncovered=lo
            for x,y in sorted((x,y) for d,e,x,y in region if d<=dl<=dh<=e):
                if x<=uncovered:uncovered=max(uncovered,y+1)
            if uncovered<=hi:
                raise ValueError(f"missing parameters m={a}..{b} D={dl}..{dh} X={uncovered}")
    return bands


def six_tables(folders,avoid,lo,hi):
    folder=folders[9].parent/"6"
    folder.mkdir(exist_ok=True)
    (folder/"region-prices.txt").write_bytes((folders[9]/"region-prices.txt").read_bytes())
    for q in range(3,52,3):
        with (folder/f"root-{q}.txt").open("w") as out:
            subprocess.run([avoid,"51","1",str(q),"--design",str(lo),str(hi),str(min(q,6))],stdout=out,check=True)
    folders[6]=folder


def fit_rules(folders,lo,hi,bank,train):
    prior=json.load(gzip.open(HERE/"near-component-prices.json.gz"))["51"]
    candidates=[r["rules"] for i,r in enumerate(prior)if i in (2,5) or r["lo"]<=lo<=r["hi"]]
    candidates+=bank["rules"]
    for h,marks,name,dest in ((9,3,"long-bounds",9),(0,3,"reverse-bounds",9),
                              (6,2,"p6-forward",6),(0,2,"p6-reverse",6)):
        os.chdir(folders[h]);table.cache_clear();upper.cache_clear()
        key=f"{lo}-{hi}-{name}"
        if train:bank["planes"][key]=[]
        output=[]
        for ix,initial in enumerate(candidates):
            for j,scale in enumerate((.7,1,1.3)):
                rule=deepcopy(initial)
                for entry in rule.values():
                    entry["slopeI"]=[round(v*scale)for v in entry["slopeI"]]
                if train:
                    guess={}
                    def choose(mode):
                        def fit(target,rows,closure,cost):
                            prices=fit_plane(target,rows,closure,cost)
                            guess[mode]=list(map(str,prices))
                            return prices
                        return fit
                    dual={mode:choose(mode) for mode in prior[0]["dual"]}
                else:
                    dual=bank["planes"][key][3*ix+j]
                coeff=coefficients(51,lo,hi,rule,dual,hub="forward" if h else "reverse",marks=marks)
                output.append(" ".join(map(str,(lo,hi,*coeff))))
                if train:bank["planes"][key].append(guess)
        (folders[dest]/f"{name}.txt").write_text("\n".join(output)+"\n")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grouped",action="store_true",help="verify the interval using the grouped regional label bounds")
    parser.add_argument("--train",action="store_true")
    parser.add_argument("--write-table",action="store_true")
    parser.add_argument("--cross-check",action="store_true",help="compare each cycle class to the slow exact transfer on the first box")
    args=parser.parse_args()
    tag="grouped-socket" if args.grouped else "joint-socket"
    bankfile=HERE/f"{tag}-prices.json.gz"
    boxesfile=HERE/f"{tag}-boxes.txt"
    receipt=HERE/f"{tag}-margins.txt"
    leanfile="GroupedSocketBands.lean" if args.grouped else "JointSocketBands.lean"
    bank=json.load(gzip.open(bankfile))
    boxes=[tuple(map(int,row.split())) for row in boxesfile.read_text().splitlines()]
    bands=check_cover(boxes,976 if args.grouped else 926)
    rows=[]
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        programs={}
        for name,source in (("mass",HERE/"joint_hub_bounds.cpp"),("caps",HERE/"rooted_socket_bounds.cpp"),
                            ("transfer",HERE/"accumulate_cycle_prices.cpp"),("avoid",ABSORPTION/"avoidance.cpp")):
            programs[name]=work/name
            flags=["-DWILD_NUMBER_GROUPED_REGIONS"] if args.grouped and name in ("mass","caps") else []
            subprocess.run([os.environ.get("CXX","c++"),*flags,"-O2","-std=c++20","-fsanitize=undefined",
                            "-fno-sanitize-recover=all",str(source),"-o",str(programs[name])],check=True)
        types=work/"supports.txt"
        masks=support_bank(types)
        for lo,hi in bands:
            folders=make_tables(work,programs["avoid"],lo,hi)
            six_tables(folders,programs["avoid"],lo,hi)
            fit_rules(folders,lo,hi,bank,args.train)
            for bounds in [row for row in boxes if row[:2]==(lo,hi)]:
                cs={}
                def query(program,mode,h,target):
                    return subprocess.check_output([programs[program],mode,str(h),*map(str,bounds),str(target)],
                                                   cwd=folders[h],text=True)
                for h in (0,1,2,5):
                    for line in query("caps","caps",h,0).splitlines():
                        q,value=map(int,line.split());cs[h,q]=Fraction(value,UNIT)
                def cap(h,q):return min(cs[h,q],cs[0,q-h])
                prices=different_prices(cap,programs["transfer"],types,masks)
                if args.cross_check and not rows:
                    original=exterior_classes(cap)
                    if set(original)!=set(prices) or any(prices[k]<v for k,v in original.items()):
                        raise ArithmeticError("small-rounding comparison failed")
                joint=ceil(UNIT*joint_cost(lo,hi,*bounds[2:4],cap,prices,overlap_credit(cap)))
                same=ceil(UNIT*elementary(cap))
                mass,cells,tests=map(int,query("mass","joint",9,same+joint+1).split())
                if mass<=same+joint:raise ArithmeticError("insufficient connected-frame mass")
                rows.append((*bounds,mass,same,joint))
                print(f"{bounds}: mass {mass}, prices {same}+{joint}, cells {cells}, root tests {tests}",flush=True)
            os.chdir(HERE)
    if args.train:
        with gzip.open(bankfile,"wt")as fp:json.dump(bank,fp,separators=(",",":"))
    text="".join(" ".join(map(str,row))+"\n"for row in rows)
    if args.write_table:receipt.write_text(text)
    elif text!=receipt.read_text():raise ArithmeticError("changed receipt")
    if not args.write_table:
        lean=(HERE.parent/leanfile).read_text().split("def rows : List Row := [")[1].split("]")[0]
        embedded=[tuple(map(int,row.split(",")))for row in re.findall(r"\(([^()]+)\)",lean)]
        if embedded!=rows:raise ArithmeticError("Lean and arithmetic receipts differ")

if __name__=="__main__":
    main()
