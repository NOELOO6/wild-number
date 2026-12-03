"""Find three deletion layouts for Wolfe's perfect one-factorization of K52."""
from itertools import combinations
from random import Random

STARTER = [(2,29),(3,35),(4,16),(5,33),(6,43),(7,15),(8,19),(9,30),
           (10,41),(11,46),(12,17),(13,20),(14,28),(18,38),(21,27),(22,23),
           (24,48),(25,34),(26,36),(31,47),(32,49),(37,39),(40,44),(42,45)]

def translate(x, k):
    return (x+k)%50 if x<50 else x

def factorization():
    base = STARTER+[(0,50),(1,51)]
    return [[(translate(a,k),translate(b,k)) for a,b in base] for k in range(50)]+[
        [(a,a+25) for a in range(25)]+[(50,51)]]

def connected(vertices, edges):
    parent = list(range(52))
    def root(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for a,b in edges:
        parent[root(a)] = root(b)
    return len({root(a) for a in vertices}) == 1

def wild_edges(triples):
    return [(a,y) for a,b,c in triples for y in (b,c)]

def works(factors,r,triples):
    v = set(range(52))-{r}
    assert sorted(x for t in triples for x in t) == sorted(v)
    wild = wild_edges(triples)
    return all(connected(v,wild+[(a,b) for a,b in f if a!=r and b!=r]) for f in factors)

def main():
    factors = factorization()
    all_points = set(range(52))
    assert all(len({v for e in f for v in e}) == 52 for f in factors)
    assert len({tuple(sorted(e)) for f in factors for e in f}) == 1326
    assert all(connected(all_points,f+g) for f,g in combinations(factors,2))
    rng=Random(520051)
    layouts={}
    for r in (0,50,51):
        vertices=sorted(all_points-{r})
        for i in range(10000):
            rng.shuffle(vertices)
            triples=sorted(tuple(sorted(vertices[k:k+3])) for k in range(0,51,3))
            if works(factors,r,triples):
                layouts[r]=triples
                print(r,i+1,triples)
                break
        else:
            raise RuntimeError(f"no witness at root {r}")
    for r in range(52):
        triples=[[translate(x,r) for x in t] for t in layouts[0]] if r<50 else layouts[r]
        assert works(factors,r,triples)
    print("all 1275 matching pairs and all 52 deletions pass")
    return layouts

if __name__ == "__main__":
    main()
