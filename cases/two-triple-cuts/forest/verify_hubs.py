"""Verify the coupled six-point/nine-point K51 frame sieve on the stated bands."""
import argparse
import gzip
import json
import os
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path
from component_profiles import ABSORPTION
from verify import HERE, coefficients, table, upper

def write_tables(directory, program, lo, hi, reserve):
    directory.mkdir(exist_ok=True)
    shutil.copyfile(HERE/"region-prices.txt", directory/"region-prices.txt")
    for q in range(3,52,3):
        with (directory/f"root-{q}.txt").open("w") as out:
            subprocess.run([str(program), "51","1",str(q),"--design",str(lo),str(hi),
                            str(min(q,reserve))],stdout=out,check=True)

def fit_plane(target, rows, closures, costs):
    import numpy as np
    from scipy.optimize import linprog
    values=np.array([float(cost) for cost in costs])
    scale=max(abs(values))
    if scale == 0:
        return [Fraction(0)]*len(target)
    normals=np.array([row for row,_ in rows])
    fit=linprog(target,A_ub=-normals,b_ub=-values/scale,
                bounds=[(None,None)]*(len(target)-closures)+[(None,0)]*closures,method="highs")
    if not fit.success:
        raise ArithmeticError(fit.message)
    return [Fraction(round(x*scale*10**15),10**15) for x in fit.x]

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--train",type=Path,help="regenerate candidate planes with SciPy and save gzip")
    ap.add_argument("--range",type=int,nargs=2,metavar=("FIRST","LAST"))
    ap.add_argument("--ratio",type=Fraction,default=Fraction(1,2))
    args=ap.parse_args()
    bank=json.load(gzip.open(HERE/"near-component-prices.json.gz"))["51"]
    if args.train:
        destination=args.train.resolve()
        records={}
    else:
        records=json.load(gzip.open(HERE/"hub-prices.json.gz"))
    lo,hi=args.range or (425,1275)
    bands=[]
    for a,b in sorted(set((r["lo"],r["hi"]) for r in bank)):
        start=max(lo,a)
        while start<=min(hi,b):
            end=min(start+24,b,hi,775 if start<=775 else 1275)
            bands.append((start,end))
            start=end+1
    ratio=args.ratio
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        verify=work/"hub-check";avoid=work/"avoidance"
        for source, target in ((HERE/"check.cpp",verify),(ABSORPTION/"avoidance.cpp",avoid)):
            subprocess.run([os.environ.get("CXX","c++"),"-O2","-std=c++20","-fsanitize=undefined",
                            "-fno-sanitize-recover=all",str(source),"-o",str(target)],check=True)
        for lo,hi in bands:
            key=f"{lo}-{hi}-{ratio}"
            if args.train:
                records[key]={}
            laws=[r for r in bank if r["lo"]<=lo<=hi<=r["hi"]]
            for direction, reserve in (("forward",6),("reverse",0)):
                folder=work/direction
                write_tables(folder,avoid,lo,hi,reserve)
                os.chdir(folder)
                table.cache_clear()
                upper.cache_clear()
                if args.train:
                    records[key][direction]=[]
                lines=[]
                for index, rule in enumerate(laws):
                    if args.train:
                        planes={}
                        def choose(mode):
                            def train(target,rows,closures,costs):
                                result=fit_plane(target,rows,closures,costs)
                                planes[mode]=list(map(str,result))
                                return result
                            return train
                        dual={mode:choose(mode) for mode in rule['dual']}
                        records[key][direction].append(planes)
                    else:
                        dual=records[key][direction][index]
                    values=coefficients(51,lo,hi,rule["rules"],dual,hub=direction,cancellation=ratio)
                    lines.append(" ".join(map(str,[lo,hi,*values])))
                path=work/"forward"/("long-bounds.txt" if reserve else "reverse-bounds.txt")
                path.write_text("\n".join(lines)+"\n")
            subprocess.run([str(verify),"--hub-ratio",str(lo),str(hi),str(ratio.numerator),
                            str(ratio.denominator)],cwd=work/"forward",check=True)
            if args.train:
                with gzip.open(destination,"wt") as fp:
                    json.dump(records,fp,separators=(",",":"))
        os.chdir(HERE)
if __name__=="__main__":
    main()
