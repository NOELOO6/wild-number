"""Compare the swap formulas with all ordinary transpositions for three marked layouts."""
from itertools import combinations
from random import Random


def components(edges, blocks, skip=()):
    parent = list(range(max(blocks)+1))

    def find(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for i, (x, y) in enumerate(edges):
        if i not in skip:
            a,b = find(blocks[x]),find(blocks[y])
            parent[b] = a
    return [find(k) for k in range(len(parent))]


def count_swaps(edges, blocks):
    """Block zero is the singleton and vertex zero is its only member."""
    cc = components(edges, blocks)
    n = len(set(cc))
    bridges = {i for i in range(len(edges)) if len(set(components(edges,blocks,(i,)))) > n}
    if n == 1:
        pairs = sum(len(set(components(edges,blocks,(i,j)))) > 1
                    for i,j in combinations(set(range(len(edges)))-bridges,2))
        return 'spoiled', (len(bridges)-1)**2 + 2*pairs
    if n == 2:
        sides = {k:0 for k in cc}
        ends = {k:0 for k in cc}
        for v, block in enumerate(blocks):
            if v:
                sides[cc[block]] += 1
        for i in bridges:
            for v in edges[i]:
                if v:
                    ends[cc[blocks[v]]] += 1
        a,b = sides
        return 'repaired', sides[a]*sides[b] - ends[a]*ends[b]
    return 'repaired',0


def direct_count(edges, blocks):
    connected = len(set(components(edges,blocks))) == 1
    total = 0
    for x,y in combinations(range(1,len(blocks)),2):
        if blocks[x] == blocks[y]:
            continue
        blocks[x],blocks[y] = blocks[y],blocks[x]
        total += (len(set(components(edges,blocks)))==1) != connected
        blocks[x],blocks[y] = blocks[y],blocks[x]
    return ('spoiled' if connected else 'repaired'), total


def palette(n):
    # Vertices are the point at infinity, then the n ordinary residues.
    for c in range(n):
        yield [(0,c+1)]+[(1+(c-i)%n,1+(c+i)%n) for i in range(1,(n+1)//2)]


def layout(n, seed):
    order = list(range(1,n+1))
    Random(seed).shuffle(order)
    blocks = [0]*(n+1)
    for i,v in enumerate(order):
        blocks[v] = 1+i//3
    return blocks


if __name__ == '__main__':
    for n,seed in [(15,267),(27,318),(51,172)]:
        blocks = layout(n,seed)
        counts = {'spoiled':0, 'repaired':0}
        for matching in palette(n):
            answer = count_swaps(matching,blocks)
            assert answer == direct_count(matching,blocks)
            counts[answer[0]] += 1
        print(f'K{n}, {n} matching checks, {counts}')
    # A failed long component in a concrete K51 coloring. Whole-color costs
    # already leave surviving swaps, without tracking which costs overlap.
    bs = layout(51,104)
    costs = [count_swaps(matching,bs) for matching in palette(51)]
    failed = [i for i,(label,_) in enumerate(costs) if label == 'repaired']
    assert failed == [45]
    assert costs[45][1] == 590
    assert sum(n for label,n in costs if label == 'spoiled') == 568
    print('K51 seed 104 has at least 22 simultaneous repairs.')
