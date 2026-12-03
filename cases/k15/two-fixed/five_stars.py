"""Exact fixed-deletion orbit averages for five aligned ring attachments at K16."""
from collections import Counter
from itertools import combinations, combinations_with_replacement

STAR = [3, 5, 7, 9, 11, 14, 13]
LAYOUTS = [
    [1, 1058, 16576, 38912, 8204, 784],
    [1, 8720, 53248, 1216, 44, 2306],
    [1, 16450, 43008, 4144, 1036, 896],
]
GROUP_SIZE = 15360


def flip(x):
    return x ^ 1 if x >= 2 else x


def pool(color):
    first = ((0, 2+2*color), (1, STAR[color]))
    points = set(range(2,16)) - {b for _, b in first}

    def pair(remaining, picked, orbits):
        if not remaining:
            yield tuple(sorted(first + tuple(picked)))
            return
        a = min(remaining)
        for b in sorted(remaining - {a}):
            kind = (a//2, b//2, (a^b)&1)
            if a//2 == b//2 or kind in orbits:
                continue
            yield from pair(remaining-{a,b}, picked+[(a,b)], orbits|{kind})

    yield from pair(points, [], set())


def generators():
    identity = list(range(16))
    for i in range(5):
        g = identity.copy()
        a = 2+2*i
        g[a],g[a+1] = g[a+1],g[a]
        yield g
    for i in range(4):
        g = identity.copy()
        a = 2+2*i
        g[a:a+4] = [a+2,a+3,a,a+1]
        yield g
    # On the four displaced endpoints the star permutation is a four-cycle.
    g = identity.copy()
    g[12:] = [14,15,13,12]
    yield g


def transform(row, g):
    hi = g[row[0][1]] & 1
    pairs = [(g[a],g[b]) for a,b in row]
    if hi:
        pairs = [(flip(a),flip(b)) for a,b in pairs]
    return tuple(sorted(tuple(sorted(e)) for e in pairs))


def shape(row):
    # Five edge-orbit resources: edges inside the aligned rings, between the
    # two groups, and inside the displaced rings; then the two spoke types.
    shares = [0] * 5
    for a,b in row[2:]:
        shares[(a >= 12) + (b >= 12)] += 1
    shares[3 + (row[0][1] >= 12)] = 1
    return tuple(shares)


def sealed(row, cuts):
    partners = [0]*16
    for a,b in row:
        partners[a],partners[b] = b,a
    return any(all((mask >> partners[v]) & 1 for v in vertices) for mask,vertices in cuts)


def checks():
    allrows = {r for c in range(7) for r in pool(c)}
    assert len(allrows) == 5*4480 + 2*5344
    gens = list(generators())
    cut_lists = []
    fixed = tuple((x,x+1) for x in range(0,16,2))
    for blocks in LAYOUTS:
        assert blocks[0]==1 and all(b.bit_count()==3 for b in blocks[1:])
        assert sum(blocks)==65535 and all(not (a&b) for a,b in combinations(blocks,2))
        both = set()
        for a,b in combinations(blocks,2):
            cut=a|b
            both.add(cut)
            both.add(sum(1<<flip(i) for i in range(16) if (cut>>i)&1))
        cuts=[(m,[v for v in range(16) if (m>>v)&1]) for m in sorted(both)]
        assert not sealed(fixed,cuts)
        cut_lists.append(cuts)
    left=allrows.copy()
    results=[]
    for rep in sorted(allrows):
        if rep not in left:
            continue
        todo=[rep]
        orbit={rep}
        while todo:
            r=todo.pop()
            for g in gens:
                rr=transform(r,g)
                if rr not in orbit:
                    orbit.add(rr)
                    todo.append(rr)
        assert orbit <= left and all(shape(r)==shape(rep) for r in orbit)
        left-=orbit
        assert GROUP_SIZE % len(orbit)==0
        losses=tuple(sum(sealed(r,cuts) for r in orbit)*(GROUP_SIZE//len(orbit))
                     for cuts in cut_lists)
        results.append((len(orbit),shape(rep),losses))
    assert not left and len(results)==9
    # The observations are integers. Distinct row choices can lose the same
    # layout; counting every lost layout once per offending pair gives an upper bound.
    counts=Counter()
    for choices in combinations_with_replacement(range(9),7):
        total=tuple(sum(results[i][1][j] for i in choices) for j in range(5))
        if total!=(20,20,2,5,2):
            continue
        losses=tuple(sum(results[i][2][k] for i in choices) for k in range(3))
        counts[min(losses)]+=1
    for result in results: print(result)
    assert sum(counts.values())==291 and max(counts)==15296
    print(sum(counts.values()), 'profiles;', GROUP_SIZE-max(counts), 'surviving relabelings in the worst bound')


if __name__ == '__main__':
    checks()
