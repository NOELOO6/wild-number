"""Normal forms for two residual colors on eight labelled pairs."""
from itertools import combinations, product

def partitions(n, minimum=2):
    if not n:
        yield ()
    for size in range(minimum,n+1):
        for tail in partitions(n-size,size):
            yield (size,)+tail

def forms():
    # S splits both ports between the two neighbours. F0/F1 use both ports
    # on alternating edges, with the trailing bit giving total cycle parity.
    seen=set()
    for sizes in partitions(8):
        modes=[['D'] if k==2 else (['S','F0','F1'] if k%2==0 else ['S']) for k in sizes]
        for modes1 in product(*modes):
            pieces=list(zip(sizes,modes1))
            for root,component in enumerate(pieces):
                seen.add((component,)+tuple(sorted(pieces[:root]+pieces[root+1:])))
    return sorted(seen)

def normal(form):
    rows=[[],[]]; bundles=[]; start=0
    for k,mode in form:
        if mode=='D':
            for z in (0,1):
                for x in (0,1):
                    rows[z].append((2*start+x,2*(start+1)+(x^z)))
            bundles.extend([(start,start+1)]*2)
        else:
            for i in range(k):
                u,v=start+i,start+(i+1)%k
                bundles.append(tuple(sorted((u,v))))
                if mode=='S':
                    for z in (0,1):
                        rows[z].append((2*u+(1-z),2*v+z))
                else:
                    e=int(mode=='F1' and i==k-1)
                    for x in (0,1):
                        rows[i%2].append((2*u+x,2*v+(x^e)))
        start+=k
    assert start==8 and all(sorted(v for edge in row for v in edge)==list(range(16)) for row in rows)
    assert len({tuple(sorted(e)) for row in rows for e in row})==16
    return rows,bundles
def bad_table(form):
    rows,_=normal(form)
    table=[0]*65536
    for f in range(128):
        def pt(x):return x ^ (((2*f)>>(x//2))&1)
        for row in rows:
            edges=[(1<<pt(x))|(1<<pt(y)) for x,y in row]
            for a,b in combinations(edges,2):table[a|b]|=1<<f
            for a,b,c in combinations(edges,3):table[a|b|c]|=1<<f
    return table


def read_certificate(path):
    for line in path.read_text().splitlines():
        form, prices, weights = (list(map(int, field.split())) for field in line.split("|"))
        if len(weights) % 2:
            raise ValueError("unpaired design weight")
        labels = ('D', 'S', 'F0', 'F1')
        yield tuple((c//4, labels[c%4]) for c in form), prices, list(zip(weights[::2],weights[1::2]))


def main():
    from pathlib import Path
    import verify as base
    here = Path(__file__).resolve().parent
    certs = list(read_certificate(here/'residual-prices.txt'))
    assert sorted(f for f, _, _ in certs) == forms() and len(certs) == 29
    row_costs = base.score_rows()
    layouts = []
    for line in (here/'designs.txt').read_text().splitlines():
        groups = [sum(1<<v for v,g in enumerate(line) if int(g)==i) for i in range(6)]
        layouts.append([a|b for a,b in combinations(groups,2)])
    from fractions import Fraction
    worst = Fraction(0)
    for form, prices, weights in certs:
        _, bundles = normal(form)
        capacity = [0 if i==j else 2 for i,j in base.EDGES]
        for edge in bundles:
            capacity[base.EDGES.index(edge)] -= 1
        assert len(prices) == len(capacity) == 36 and min(capacity) >= 0
        assert weights and all(0<=d<len(layouts) and w>0 for d,w in weights)
        flags = bad_table(form)
        def known(d):
            bad = 0
            for cut in layouts[d]:
                bad |= flags[cut]
            return bad.bit_count() + 8*row_costs[d][0]
        charge = sum(known(d)*w for d,w in weights) + sum(n*y for n,y in zip(capacity,prices))
        excess = 0
        for i, coords in enumerate(base.USED):
            if all(capacity[j] for j in coords):
                cost = 8*sum(w*row_costs[d][i] for d,w in weights)
                excess = max(excess,cost-sum(prices[j] for j in coords))
        fraction = Fraction(charge + 12*excess,128*sum(w for _,w in weights))
        assert fraction <= Fraction(24,25), (form,fraction)
        worst = max(worst,fraction)
    print(f"All {len(certs)} rooted forms passed. Worst failure bound {worst}.")


if __name__ == '__main__':
    main()
