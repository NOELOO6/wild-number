"""Check the K51 shared-pair certificate for perfect one-factorizations of K52."""
import argparse
from fractions import Fraction
from functools import cache
import gzip
import json
from math import comb, floor, ceil
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile

from component_profiles import ABSORPTION
from verify import HERE, coefficients, table, upper
from verify_hubs import fit_plane
sys.path.insert(0,str(HERE.parent))
from same_color_pairs import attached, pairings
from socket_pair_moment import different_colors, maximum_type_price
from cut_transfer import rooted

ENDPOINTS=(60482,62315,64148,65981,67814,69647,71480,73312,76978,
           80644,84310,87975,91641,95307,102638,109969,117300)
UNIT=10**12


def files(directory, avoid, reserve):
    directory.mkdir()
    raw=(HERE/"region-prices.txt").read_text().rstrip()+"\n"+(HERE/"socket-region-prices.txt").read_text()
    (directory/"region-prices.txt").write_text(raw)
    for q in range(reserve or 3,52,3):
        with (directory/f"root-{q}.txt").open("w") as out:
            subprocess.run([str(avoid),"51","1",str(q),"--design","1275","1275",str(reserve)],
                           stdout=out,check=True)


def elementary(cap):
    @cache
    def evaluate(hubs, triples, root):
        if not hubs:
            return Fraction(triples==0 and root==0)
        h,*rest=hubs
        total=Fraction(0)
        for j in range(triples+1):
            for r in range(root+1):
                p=min(attached(h,j,r),cap(h,h+3*j)*pairings(h+3*j+r))
                total+=comb(triples,j)*p*evaluate(tuple(rest),triples-j,root-r)
        return total
    return Fraction(51*756,pairings(52))*evaluate((2,1,1,5),14,1)


def prices(direction, train, bank):
    rules=json.load(gzip.open(HERE/"near-component-prices.json.gz"))["51"]
    # These proposals are checked on the 1275-design tables regardless of
    # the parameter region where the original coefficients were first proposed.
    rule=rules[2 if direction=="forward" else 5]
    if train:
        bank[direction]={}
        def choose(mode):
            def trial(target,rows,closures,costs):
                values=fit_plane(target,rows,closures,costs)
                bank[direction][mode]=list(map(str,values))
                return values
            return trial
        dual={mode:choose(mode) for mode in rule["dual"]}
    else:
        dual=bank[direction]
    table.cache_clear()
    upper.cache_clear()
    result=coefficients(51,1275,1275,rule["rules"],dual,hub=direction,
                        cancellation=Fraction(0),marks=3)
    Path("p9.txt").write_text(" ".join(map(str,[1275,1275,*result]))+"\n")


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--train",type=Path,help="generate rational candidate planes using SciPy")
    ap.add_argument("--write-table",type=Path,help="save certified interval and moment enclosures")
    ap.add_argument("--no-squares",action="store_true",help="test all root types with no square, and no ordinary six-cycle")
    args=ap.parse_args()
    types=[p for p in rooted(26) if min(p)>=3 and 3 not in p[1:]]
    if len(types)!=221: raise ArithmeticError("incomplete alternating-cycle census")
    family="sparse-cycle" if args.no_squares else "hamiltonian"
    receipt_path=args.write_table.resolve() if args.write_table else HERE/f"{family}-margins.txt"
    receipt=[]
    destination=args.train.resolve() if args.train else None
    bank={} if destination else json.load(gzip.open(HERE/"hamiltonian-hub-prices.json.gz"))
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        checker=work/"pair-bounds"; avoid=work/"avoidance"
        for source, exe in ((HERE/"hub_pair_bounds.cpp",checker),(ABSORPTION/"avoidance.cpp",avoid)):
            subprocess.run([os.environ.get("CXX","c++"),"-O2","-std=c++20","-fsanitize=undefined",
                            "-fno-sanitize-recover=all",str(source),"-o",str(exe)],check=True)
        folders={}
        for h in (0,1,2,5,9):
            folders[h]=work/str(h)
            files(folders[h],avoid,h)
        for h,direction in ((9,"forward"),(0,"reverse")):
            os.chdir(folders[h])
            prices(direction,destination,bank)
        if destination:
            with gzip.open(destination,"wt") as fp:
                json.dump(bank,fp,separators=(",",":"))
        lo=58650;worst=None
        for hi in ENDPOINTS:
            caps={}
            def query(mode,h):
                return subprocess.check_output([str(checker),mode,str(h),str(lo),str(hi)],
                                               cwd=folders[h],text=True)
            for h in (0,1,2,5):
                for line in query("caps",h).splitlines():
                    q,cap=map(int,line.split());caps[h,q]=Fraction(cap,UNIT)
            def cap(h,q):
                return min(caps[h,q],caps[0,q-h])
            short,forward=map(int,query("long",9).split())
            _,reverse=map(int,query("long",0).split())
            p9=Fraction(short-forward-reverse,UNIT)
            different=maximum_type_price(types,cap) if args.no_squares else different_colors((26,),cap)
            one=elementary(cap)
            margin=150*p9-one-different
            if margin<=0:
                raise ArithmeticError(f"uncovered X in [{lo},{hi}]")
            minimum=floor(10**9*margin)
            worst=minimum if worst is None else min(worst,minimum)
            print(f"{lo}..{hi} margin {minimum}/10^9",flush=True)
            receipt.append((lo,hi,floor(UNIT*p9),ceil(UNIT*different),ceil(UNIT*one)))
            lo=hi+1
        if lo!=117301:
            raise ArithmeticError("incomplete X coverage")
        print(f"All {len(types) if args.no_squares else 1} candidate cycle types, {len(ENDPOINTS)} intervals, minimum {worst}/10^9.")
        checked="".join(" ".join(map(str,row))+"\n" for row in receipt)
        if args.write_table:
            receipt_path.write_text(checked)
        elif checked!=receipt_path.read_text():
            raise ArithmeticError("the numerical bounds differ from the Lean table")
        if not args.write_table:
            lean=(HERE.parent/("SparseCyclePairs.lean" if args.no_squares else "HamiltonianPairs.lean")).read_text().split("def rows : List Row := [",1)[1].split("]",1)[0]
            literal=[tuple(map(int,row.split(","))) for row in re.findall(r"\(([^()]+)\)",lean)]
            if literal!=receipt:
                raise ArithmeticError("Lean row literals differ from checked enclosures")
        os.chdir(HERE)


if __name__=="__main__":
    main()
