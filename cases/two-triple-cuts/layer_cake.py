"""Couple fixed-tip directed cost distributions by matching their upper level sets."""
from collections import Counter, defaultdict
from functools import cache
from math import comb
from four_cells import pair_count
from joint_transfers import supports


def tip_roles(inside,cross,outside,mark,side,opposing_kind=None):
    roles=[2*(inside if side==0 else outside),cross,int(side==mark)]
    if opposing_kind is not None:
        roles[opposing_kind]-=1
        assert roles[opposing_kind]>=0
        yield opposing_kind,1,1
    for k,w in enumerate(roles):
        if w:yield k,0,w


@cache
def levels_atom(p,j,t,h,beta,mate,last,bounds):
    n = 2*p-1
    a,b,alpha=3*j,2*t-beta,j%2
    k=(a-alpha)//2
    inside=h-(beta+mate==2)
    cross=2*(t-h)-(beta+mate==1)
    outside=p-2*t+h-(beta+mate==0)
    special=beta+last
    counts=(outside,cross,inside)
    lm=1-mate if alpha else -1
    rm=1-mate if not alpha else -1
    tally=Counter()
    for x in range(min(k,inside)+1):
        for y in range(max(0,k-x-outside),min(k-x,cross)+1):
            z=k-x-y
            i=2*x+y+alpha*mate
            if i%3==0:continue
            g=int(i%3==2)
            lp=i,a-i,lm,y,g
            rp=b-i,n-a-b+i,rm,cross-y,1-g
            draw=(z,y,x)
            w=comb(inside,x)*comb(cross,y)*comb(outside,z)
            seen,rem=divmod(w*draw[special],counts[special])
            assert not rem
            for gamma,mult in ((0,w-seen),(1,seen)):
                if not mult:continue
                lmark=int(beta!=last) if gamma==1 and g==1-beta else None
                rmark=int(beta!=last) if gamma==0 and 1-g==1-beta else None
                for lc,ld,lw in tip_roles(x,y,z,lm,g,lmark):
                    for rc,rd,rw in tip_roles(inside-x,cross-y,outside-z,rm,1-g,rmark):
                        cost=pair_count(lp,rp,lc,rc,bounds)
                        if cost:
                            key=(i,mate,gamma,int(lc==2 or rc==2),ld+rd)
                            tally[key,cost]+=mult*lw*rw
    return tuple(tally.items())


def distributions(parts,bounds,js,ss):
    p=sum(parts)
    result=defaultdict(Counter)
    for (t,h,beta,mate,last), mult in supports(parts).items():
        b=2*t-beta
        if b%3 or b//3 not in ss:continue
        for j in js:
            for (key,cost),w in levels_atom(p,j,t,h,beta,mate,last,bounds):
                result[j,b//3,key][cost]+=mult*w
    return result


def couple(left,right):
    l=sorted(left.items(),reverse=True)
    r=sorted(right.items(),reverse=True)
    x=y=w=v=total=0
    while x<len(l) and y<len(r):
        if not w:w=l[x][1]
        if not v:v=r[y][1]
        count=min(w,v)
        total+=count*min(l[x][0],r[y][0])
        w-=count;v-=count
        x+=not w;y+=not v
    return total


def layer_table(parts,bounds=(),js=None,ss=None):
    p=sum(parts);largest=(2*p-1)//6
    js=set(js or range(1,largest+1));ss=set(ss or range(1,largest+1))
    prof=distributions(parts,bounds,js|ss,js|ss)
    price=[[0]*(largest+1) for _ in range(largest+1)]
    for (j,s,(i,eta,gamma,cm,dm)),hist in prof.items():
        if j in js and s in ss and (s,j,(i,gamma,eta,dm,cm)) in prof:
            price[j][s]+=couple(hist,prof[s,j,(i,gamma,eta,dm,cm)])
    return price
