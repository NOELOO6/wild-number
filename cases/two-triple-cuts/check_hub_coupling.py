"""Check induced-deletion NBC errors using chromatic polynomials on all six-vertex graphs."""
from itertools import combinations
from functools import cache
import argparse

def stable_partitions(n, pairs):
    """Represent each set partition by its internal pairs and falling-factorial degree."""
    def put(i, parts, edges):
        if i == n:
            yield edges, len(parts)
            return
        for j, block in enumerate(parts):
            addition = sum(1 << pairs.index((x,i)) for x in block)
            yield from put(i+1,parts[:j]+[block+[i]]+parts[j+1:],edges|addition)
        yield from put(i+1, parts+[[i]], edges)
    return list(put(0,[],0))

def falling(n):
    result=[[1]]
    for i in range(n):
        row=[0]*(i+2)
        for j,x in enumerate(result[-1]):
            row[j]-=i*x
            row[j+1]+=x
        result.append(row)
    return result

@cache
def errors(n):
    pairs=list(combinations(range(n),2))
    parts=stable_partitions(n,pairs)
    basis=falling(n)
    result=[]
    for graph in range(1<<len(pairs)):
        counts=[0]*(n+1)
        for internal,k in parts:
            if not graph & internal:
                counts[k] += 1
        chrom=[sum(counts[k]*basis[k][j] for k in range(j,n+1)) for j in range(n+1)]
        total=0; row=[]
        for j in range(n+1):
            total+=chrom[n-j]
            diff=(-1)**j*(total-int(graph==0))
            assert diff>=0
            row.append(diff)
        result.append(row)
    return result

def main(n):
    pairs=list(combinations(range(n),2))
    child=errors(n-1)
    parent=errors(n)
    def edge_map(v):
        return [i for i,pair in enumerate(pairs) if v not in pair]
    maps=[edge_map(v) for v in range(n)]
    for graph,big in enumerate(parent):
        for mapping in maps:
            sub=sum((graph>>i & 1)<<k for k,i in enumerate(mapping))
            assert all(a>=b for a,b in zip(big,child[sub]))
    print(f"Verified {len(parent)} graphs, {n*len(parent)} induced deletions and every truncation degree.")

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n",type=int,nargs="?",default=6,choices=range(2,7))
    main(ap.parse_args().n)
