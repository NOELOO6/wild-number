"""Replay the K51 distinct-root nine-socket pair moments."""
import argparse
import gzip
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from math import ceil, floor
from pathlib import Path
from component_profiles import ABSORPTION
from verify import coefficients, table, upper
HERE=Path(__file__).resolve().parent
from verify_hamiltonian import elementary
from verify_hubs import fit_plane
sys.path.insert(0,str(HERE.parent))
from distinct_socket_pairs import rooted_upper, exterior_upper

UNIT=10**12
BANDS=[(776,800),(801,825),(826,850)]
BANK=HERE/"distinct-socket-prices.json.gz"
RECEIPT=HERE/"distinct-socket-margins.txt"


def make_tables(work,avoid,lo,hi):
    folders={}
    regional=(HERE/"region-prices.txt").read_text().rstrip()+"\n"+(HERE/"socket-region-prices.txt").read_text()
    for h in (0,1,2,5,9):
        folder=work/str(h)
        folder.mkdir(exist_ok=True)
        folders[h]=folder
        (folder/"region-prices.txt").write_text(regional)
        orders=range(3 if h in (0,9) else h,52,3)
        for q in orders:
            with (folder/f"root-{q}.txt").open("w") as fp:
                subprocess.run([str(avoid),"51","1",str(q),"--design",str(lo),str(hi),str(min(q,h))],
                               stdout=fp,check=True)
    return folders


def make_prices(folder,lo,hi,h,bank,training):
    direction="forward" if h else "reverse"
    key=f"{lo}-{hi}-{h}"
    if training:
        bank["planes"][key]=[]
    os.chdir(folder)
    table.cache_clear()
    upper.cache_clear()
    prior=json.load(gzip.open(HERE/"near-component-prices.json.gz"))["51"]
    rules=[bank["rule"]]+[r["rules"] for i,r in enumerate(prior)
                if i in (2,5) or r["lo"]<=lo<=r["hi"] or r["lo"]<=hi<=r["hi"]]
    lines=[]
    for idx,rule in enumerate(rules):
        if training:
            planes={}
            def propose(mode):
                def fit(target,rows,closures,costs):
                    result=fit_plane(target,rows,closures,costs)
                    planes[mode]=list(map(str,result))
                    return result
                return fit
            dual={mode:propose(mode) for mode in prior[0]["dual"]}
        else:
            dual=bank["planes"][key][idx]
        values=coefficients(51,lo,hi,rule,dual,hub=direction,marks=3)
        lines.append(" ".join(map(str,[lo,hi,*values])))
        if training:
            bank["planes"][key].append(planes)
    return "\n".join(lines)+"\n"


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--train",action="store_true",help="refit the rational trial duals with SciPy")
    ap.add_argument("--write-table",action="store_true",help="save a new checked table")
    args=ap.parse_args()
    bank=json.load(gzip.open(BANK))
    receipt=[]
    with tempfile.TemporaryDirectory() as directory:
        work=Path(directory)
        checker,avoid=work/"bound",work/"avoid"
        for src,out in ((HERE/"rooted_socket_bounds.cpp",checker),(ABSORPTION/"avoidance.cpp",avoid)):
            subprocess.run([os.environ.get("CXX","c++"),"-std=c++20","-O2","-fsanitize=undefined",
                            "-fno-sanitize-recover=all",str(src),"-o",str(out)],check=True)
        for lo,hi in BANDS:
            dirs=make_tables(work,avoid,lo,hi)
            for h,file in ((9,"long-bounds.txt"),(0,"reverse-bounds.txt")):
                (dirs[9]/file).write_text(make_prices(dirs[h],lo,hi,h,bank,args.train))
            max_d=7*1275+min(1275,3*(1275-lo)//2)
            max_x=10*max_d+114*hi-22*1275
            box=[lo,hi,0,max_d,0,max_x]
            def query(mode,h,goal):
                return subprocess.check_output([str(checker),mode,str(h),*map(str,box),str(goal)],
                                                cwd=dirs[h],text=True)
            cs={}
            for h in (0,1,2,5):
                for line in query("caps",h,0).splitlines():
                    q,num=map(int,line.split())
                    cs[h,q]=Fraction(num,UNIT)
            def cap(h,q):
                return min(cs[h,q],cs[0,q-h])
            costs=[ceil(v*UNIT) for v in (rooted_upper(lo,hi,cap),elementary(cap),exterior_upper(cap))]
            goal=sum(costs)//150+1
            p,cells,tests=map(int,query("p9",9,goal).split())
            if 150*p<=sum(costs):raise ArithmeticError("insufficient P9")
            print(f"{lo}..{hi} P9 {p}, costs {costs}, {cells} cells, {tests} root tests",flush=True)
            receipt.append((lo,hi,p,*costs))
            os.chdir(HERE)
    if args.train:
        with gzip.open(BANK,"wt") as fp:json.dump(bank,fp,separators=(",",":"))
    text="".join(" ".join(map(str,row))+"\n" for row in receipt)
    if args.write_table:
        RECEIPT.write_text(text)
    elif RECEIPT.read_text()!=text:
        raise ArithmeticError("receipt differs from the replay")
    if not args.write_table:
        source=(HERE.parent/"DistinctSocketPairs.lean").read_text().split("def rows : List Row := [")[1].split("]")[0]
        embedded=[tuple(map(int,row.split(","))) for row in re.findall(r"\(([^()]+)\)",source)]
        if embedded!=receipt:raise ArithmeticError("Lean and replay row lists differ")

if __name__=="__main__":
    main()
