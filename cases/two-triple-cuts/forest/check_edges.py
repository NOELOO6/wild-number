"""Check matching incidence and leaf bounds directly on three complete colorings."""
from collections import defaultdict
from itertools import combinations
from math import comb


def check(mate, n):
    blocked = set()
    labels = defaultdict(int)
    for color in range(n):
        dest = lambda x: mate(color, x)
        root_mate = dest(n)
        edges = [(x, dest(x)) for x in range(n) if x < dest(x) < n]
        for x, y in edges:
            blocked.add((1 << root_mate) | (1 << x) | (1 << y))
        for group in combinations(edges, 3):
            points = [p for edge in group for p in edge]
            mask = sum(1 << p for p in points)
            for choice in combinations(points, 3):
                a = sum(1 << p for p in choice)
                b = mask ^ a
                if a > b:
                    continue
                high = any(x in choice and y in choice for x,y in group)
                labels[a,b] |= 2 if high else 1
    graph = defaultdict(dict)
    for (a,b), kind in labels.items():
        if a not in blocked and b not in blocked:
            graph[a][b] = graph[b][a] = kind == 2 or kind == 3
    counts = [0] * 4
    low_edges = sum(sum(not high for high in adj.values()) for adj in graph.values()) // 2
    edges = sum(map(len,graph.values())) // 2
    g = min(n-6,n-9) + 3*((n-10)//2)
    k = (n-10)//2
    for a, adj in graph.items():
        for b, high in adj.items():
            if b > a:
                total = [0] * 4
                for c in adj.keys() & graph[b].keys():
                    h1,h2 = adj[c],graph[b][c]
                    total[2*int(h1)+int(h2)] += 1
                    if c > b:
                        counts[int(high)+int(h1)+int(h2)] += 1
                assert max(total[1:]) <= 9
        for b,c in combinations(adj,2):
            if b & c:
                continue
            star = sum(not (d & (b|c)) for d in adj)
            path = sum(not (d & (a|c)) for d in graph[b])
            assert star <= g-k*(int(adj[b])+int(adj[c]))
            assert path <= g-k*int(adj[b])
    z,o,t,h = counts
    assert 3*z+o <= low_edges*(n-7) and o <= 9*low_edges
    assert t <= 9*low_edges and h <= 3*(edges-low_edges)
    print(f"K{n}: {low_edges} transversal-only edges, triangle counts {counts}")


def cyclic(n):
    def mate(c,x):
        if x == n:
            return c
        if x == c:
            return n
        return (2*c-x)%n
    return mate


if __name__ == "__main__":
    check(cyclic(15),15)
    check(lambda c,x: x^(c+1),15)
    check(cyclic(21),21)
