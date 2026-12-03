"""Verify two-color cycle and rooted-triple prices on the K51 continuation bands."""
import argparse
from fractions import Fraction
import gzip
import json
from math import ceil
import os
from pathlib import Path
import re
import subprocess
import tempfile
from verify_distinct_sockets import ABSORPTION, HERE, UNIT, elementary, make_prices, make_tables
from cycle_socket_moment import joint_cost

BANDS=[(851,875),(876,900),(901,925)]
BANK=HERE/"cycle-socket-prices.json.gz"
RECEIPT=HERE/"cycle-socket-margins.txt"


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--train",action="store_true",help="refit trial matching prices using SciPy")
    ap.add_argument("--write-table",action="store_true")
    args=ap.parse_args()
    bank=json.load(gzip.open(BANK))
    rows=[]
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        checker,avoid=work/"bound",work/"avoid"
        for src,out in ((HERE/"rooted_socket_bounds.cpp",checker),(ABSORPTION/"avoidance.cpp",avoid)):
            subprocess.run([os.environ.get("CXX","c++"),"-std=c++20","-O2","-fsanitize=undefined",
                            "-fno-sanitize-recover=all",str(src),"-o",str(out)],check=True)
        for lo,hi in BANDS:
            folders=make_tables(work,avoid,lo,hi)
            for h,file in ((9,"long-bounds.txt"),(0,"reverse-bounds.txt")):
                (folders[9]/file).write_text(make_prices(folders[h],lo,hi,h,bank,args.train))
            max_d=7*1275+min(1275,3*(1275-lo)//2)
            boxes=2 if lo<=900 else 4
            cuts=((0,max_d//2),(max_d//2+1,max_d)) if boxes==2 else [
                ((max_d+1)*k//boxes,(max_d+1)*(k+1)//boxes-1) for k in range(boxes)]
            for d,e in cuts:
                h=114*lo-22*1275
                xmin=10*d+max((h+9)//10,(h-9*d+1)//2)
                xmax=10*e+114*hi-22*1275
                bounds=[lo,hi,d,e,xmin,xmax]
                def query(name,reserve,target):
                    return subprocess.check_output([str(checker),name,str(reserve),*map(str,bounds),str(target)],
                                                   cwd=folders[reserve],text=True)
                cs={}
                for reserve in (0,1,2,5):
                    for line in query("caps",reserve,0).splitlines():
                        q,value=map(int,line.split())
                        cs[reserve,q]=Fraction(value,UNIT)
                def cap(r,q):
                    return min(cs[r,q],cs[0,q-r])
                same=ceil(UNIT*elementary(cap))
                joint=ceil(UNIT*joint_cost(lo,hi,d,e,cap))
                threshold=(same+joint)//150+1
                lower,cells,tests=map(int,query("p9",9,threshold).split())
                if 150*lower<=same+joint:raise ArithmeticError("nonpositive moment margin")
                rows.append((lo,hi,d,e,lower,same,joint))
                print(f"m={lo}..{hi} D={d}..{e} P9={lower} costs={same}+{joint} ({cells} cells, {tests} root tests)",flush=True)
                os.chdir(HERE)
    if args.train:
        with gzip.open(BANK,"wt")as fp:json.dump(bank,fp,separators=(",",":"))
    data="".join(" ".join(map(str,r))+"\n" for r in rows)
    if args.write_table:RECEIPT.write_text(data)
    elif RECEIPT.read_text()!=data:raise ArithmeticError("changed enclosure")
    if not args.write_table:
        lean=(HERE.parent/"CycleSocketBands.lean").read_text().split("def rows : List Row := [")[1].split("]")[0]
        vals=[tuple(map(int,row.split(","))) for row in re.findall(r"\(([^()]+)\)",lean)]
        if vals!=rows: raise ArithmeticError("Lean and Python intervals differ")

if __name__=="__main__":
    main()
