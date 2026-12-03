"""Outward-rounded integer transfer over all 1,575 rooted two-color types."""
from fractions import Fraction
from math import ceil,comb
import subprocess
from cut_transfer import partitions,rooted
from joint_transfers import supports
from socket_pair_moment import attached,price_function,typed_pairings

SHORE_SCALE=10**9
TYPE_SCALE=10**15
FRAMES=comb(51,9)*partitions(42)


def support_bank(filename, by_squares=False):
    types=sorted(rooted(26))
    if len(types)!=1575:
        raise ArithmeticError("incomplete type list")
    assignments=[supports(t) for t in types]
    masks=sorted(set().union(*assignments))
    indices={row:i for i,row in enumerate(masks)}
    with filename.open("w") as fp:
        print(len(types),file=fp)
        for t,rows in zip(types,assignments):
            encoded=(value for row,frequency in rows.items() for value in (indices[row],frequency))
            flag=int(t[0]==2)+(2*t.count(2) if by_squares else 0)
            print(flag,t[1:].count(3),len(rows),*encoded,file=fp)
    return masks


def different_prices(cap,program,filename,masks,min_size=6,expected_outside=None):
    signature=price_function(26,cap,SHORE_SCALE,signature_only=True,expected_outside=expected_outside)
    denominator=FRAMES*SHORE_SCALE**2
    def upward(value):
        return (value*1275*TYPE_SCALE+denominator-1)//denominator
    rows=[[(key,upward(v)) for key,v in signature(*m) if min(key[:2])>=min_size] for m in masks]
    def reverse(key):
        a,b,i,h,g=key
        return b,a,i,g,h
    keys=sorted({k for row in rows for k,v in row}|{reverse(k) for row in rows for k,v in row})
    index={k:i for i,k in enumerate(keys)}
    lines=[f"{len(masks)} {len(keys)}"," ".join(str(index[reverse(k)]) for k in keys)]
    for row in rows:
        packed=[len(row),*(val for k,v in row for val in (index[k],v))]
        lines.append(" ".join(map(str,packed)))
    result=subprocess.check_output([program,filename],input="\n".join(lines),text=True)
    return {(int(r),int(k)):Fraction(int(v),TYPE_SCALE)
            for r,k,v in (line.split() for line in result.splitlines())}


def overlap_credit(cap):
    """Remove part of the mixed charge whenever both socket triples are rooted."""
    def shore(v,w,h,g,root,cross):
        a,b=v-h,w-g
        density=Fraction(attached(h,g,a//3,b//3,root)[cross],typed_pairings(v,w,root)[cross])
        price=min(density,cap(h,v)*cap(g,w))
        return ceil(price*comb(v,h)*comb(w,g)*partitions(a)*partitions(b)*SHORE_SCALE)
    left=shore(2,4,2,1,-1,2)
    right=shore(1,44,1,5,1,1)
    return Fraction(2*41*max(0,left-3*SHORE_SCALE)*right,FRAMES*SHORE_SCALE**2)
