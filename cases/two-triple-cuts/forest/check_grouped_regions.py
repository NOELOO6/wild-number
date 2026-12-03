"""Compare regional bounds to closed sets of explicit one-factorizations."""
from collections import Counter
from itertools import combinations
from math import comb
import random
from pathlib import Path
import os
import subprocess
import tempfile

def factor(n, seed):
    m=[[(2*c-i)%n if i!=c else n for i in range(n)]+[c] for c in range(n)]
    rng=random.Random(seed)
    for _ in range(80):
        c,d=rng.sample(range(n),2);u=rng.randrange(n+1);v=u;cycle=[]
        while True:
            cycle.extend((v,m[c][v]));v=m[d][m[c][v]]
            if v==u:break
        if len(cycle)==n+1:continue
        for v in cycle:m[c][v],m[d][v]=m[d][v],m[c][v]
    assert all(sorted(row[v] for row in m)==[x for x in range(n+1) if x!=v] for v in range(n+1))
    return m

def structures(m):
    n=len(m);h=Counter();j=Counter()
    for row in m:
        p=row[n];edges=[(1<<x)|(1<<row[x])for x in range(n) if x<row[x]<n]
        for e in edges:h[e|1<<p]+=1
        for a,b,c in combinations(edges,3):j[a|b|c]+=1
    cleaned={};inside={}
    for S in j:
        vs=[v for v in range(n) if S>>v&1]
        halves=[1<<a|1<<b|1<<c for a,b,c in combinations(vs,3)]
        a=sum(t in h for t in halves)
        clean=sum(t not in h and S^t not in h for t in halves)//2
        cleaned[S]=clean;inside[S]=a*j[S]
    return h,j,cleaned,inside

def sums(data,n):
    xs=[0]*(1<<n)
    for t,v in data.items():xs[t]+=v
    for i in range(n):
        bit=1<<i
        for base in range(0,1<<n,bit*2):
            for j in range(base,base+bit):xs[j+bit]+=xs[j]
    return xs

def run(n,seed,all_subsets,program):
    m=factor(n,seed);h,j,clean,inc=structures(m);H=sum(inc.values())
    w=comb(n,2);k=n//2;tot=len(h)
    counts=[{s:1 for s in h},h,j,clean,inc,{s:t*(t-1)//2 for s,t in j.items()},{s:t-1 for s,t in j.items()}]
    if all_subsets:
        arrays=[sums(d,n)for d in counts];sets=range(1<<n)
        def extract(i):return [a[i]for a in arrays]
    else:
        rng=random.Random(seed)
        sets=[sum(1<<x for x in rng.sample(range(n),q))for q in range(n+1)for _ in range(2)]
        def extract(i):return [sum(v for s,v in d.items()if s&i==s)for d in counts]
    assert H==(n-6+3*(k-2))*tot-(k-3)*w
    X=10*sum(j.values())-sum(clean.values())
    D=sum(t-1 for t in j.values())
    rows=subprocess.check_output([program,*map(str,(n,tot,D,X))],text=True)
    # Compare the production C++ table to an independent edge-by-edge enumeration.
    limits={}
    for line in rows.splitlines():
        q,count,r0,r1,j0,b0,b1=map(int,line.split())
        limits[q,count]=(r0,r1,j0,b0,b1)
    for mask in sets:
        v,B,raw,good,I,C,D=extract(mask);q=mask.bit_count();z=n-q
        r0,r1,j0,b0,b1=limits[q,v]
        assert r0<=raw<=r1 and raw-D>=j0 and b0<=good<=b1
        a=max(0,q-3)*v
        upper=min(a,(n-6)*v+B)+(3*v-B)*max(0,(q-4)//2) if q>=6 else 0
        lower=max(0,(n-6-3*z)*v+B)
        bad=10*raw-good
        assert lower<=I<=upper and 2*bad>=I and 2*(X-bad)>=H-I
        assert C<=comb(q,3)//2 and D<=C
        F=bad-10*D
        assert I<=8*F and I+6*D<=4*F+6*C and I+4*C<=2*F+12*D
        assert I+6*C<=2*F+15*D and 4*I+3*D<=23*F+3*C and 5*I+12*C<=22*F+30*D
        assert 7*I<=38*F+6*D and 5*I<=14*F+24*D and I<=2*F+8*D
        assert B<=q*max((q-1)//2,0) and B>=w-3*k*z+3*comb(z,2)-z*max((z-1)//2,0)
        assert good>=10*raw-X+(max(0,H-upper,(n-6+3*(k-2))*(tot-v)-(k-3)*(w-B))+1)//2
        ins=[];out=[]
        for c,row in enumerate(m):
            pairs=sum(1 for x in range(n) if x<row[x]<n and (mask>>x)&(mask>>row[x])&1)
            (ins if mask>>row[n]&1 else out).append(pairs)
        assert sum(ins)==B and sum(ins)+sum(out)==comb(q,2) and sum(comb(x,3)for x in ins+out)==raw
        for g,lo,hi in [(ins,max(0,q-(n+1)//2),max(0,(q-1)//2)),(out,max(0,q-(n-1)//2),q//2)]:
            if g:assert min(g)>=lo and max(g)<=hi
    return len(sets)
DRIVER = '''
#define WILD_NUMBER_GROUPED_REGIONS
#define WILD_NUMBER_SIX_FACETS
#include "forest_bounds.hpp"
int main(int argc,char** argv){
  if(argc!=5)return 1;
  int n=stoi(argv[1]),m=stoi(argv[2]),d=stoi(argv[3]),x=stoi(argv[4]);
  int f=x-10*d;
  for(int q=0;q<=n;q++){
    auto result=groupedRegion(n,q,{m,m},{d,d},{x,x},{f,f});
    const auto &r=result.bounds;
    for(Int v=r.v.lo;v<=r.v.hi;v++){
      auto b=result.subdivisionsByCount[v];
      if(b.lo<=b.hi)
        cout<<q<<' '<<v<<' '<<r.raw.lo<<' '<<r.raw.hi<<' '<<r.minJ<<' '<<b.lo<<' '<<b.hi<<'\\n';
    }
  }
}
'''

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        folder=Path(tmp)
        source=folder/'regions.cpp';source.write_text(DRIVER)
        program=folder/'regions'
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++20','-O2','-I',str(Path(__file__).resolve().parent),source,'-o',program],check=True)
        for n,seed,all_sets in [(9,47,True),(15,19,True),(15,23,True),(51,59,False)]:
            print(n,seed,run(n,seed,all_sets,program),flush=True)
