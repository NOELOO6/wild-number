"""Cross-shore damage with distinct bridge and series-class endpoint counts."""
from functools import cache
from math import comb
from random import Random
from check_series import bridge_counts, pairings


@cache
def cycle_capacity(rank, cap):
    if not rank:
        return 0
    return max(2 * (j*j // 4) + cycle_capacity(rank - j + 1, cap)
               for j in range(2, min(cap, rank + 1) + 1))


@cache
def damage(triples, bridges, cap):
    """Maximum ordinary damage allowed by a shore of this many triple blocks."""
    best = 0
    for full in range(min(triples, 8) + 1):
        for e in range(3 * full, min(triples + 2 * full, 2 * bridges - 1) + 1):
            other = 2 * bridges - 1 - e
            outside_full = max(0, (other - (17 - triples) + 1) // 2)
            if full + outside_full > 8:
                continue
            # Each all-bridge pair in the same shore contributes four internal swaps.
            inner = comb(full, 2)
            outer = comb(outside_full, 2)
            bridge_loss = min(
                (bridges - 1)**2 - 4 * (inner + outer),
                e * (bridges - 1) - 8 * inner - max(2 * full, e - bridges),
                other * (bridges - 1) - 8 * outer - max(2 * outside_full, other - bridges))
            rank = min(17 - bridges, 8 - full - outside_full)
            class_loss = min(cycle_capacity(rank, cap), (3 * triples - e) * (cap - 1),
                             (3 * (17 - triples) - other) * (cap - 1))
            best = max(best, class_loss + bridge_loss)
    return best


def verify():
    caps = [max(damage(s, b, 6) for b in range(1, 10)) for s in range(3, 9)]
    assert caps == [58, 72, 80, 84, 86, 90]
    weak = 0
    for a in range(3, 15):
        b = 17 - a
        d = caps[min(a,b)-3]
        for i, x in bridge_counts((0, 1, 0, a)).items():
            for j, y in bridge_counts((0, 0, 0, b)).items():
                r = 9*a*b - (2*i - 1)*2*j
                if r < max(366, 4*d+134, 5*d+76, 6*d+18) or r+3*b-2*j < 404:
                    weak += comb(17, a) * x*y
    assert weak == 1633997234062286795860494336000
    assert 51 * 1000000 * (weak + 1423448568087681465556402176000 +
                           542559535832250791567032320000) < 2 * 32400 * pairings(52)
    from repair_distribution import distribution
    dist = distribution(51, 3)
    for selected, ordinary, total in ((9, 318, 348), (0, 376, 416)):
        weak = sum(w for (r, t), w in dist.items() if r < ordinary or t < total)
        price = selected * sum(dist.values()) + (51-selected)*weak
        assert 1000000 * price < 64800 * pairings(52)
    return caps


def sample(triples, trials, seed):
    sockets = [0] + [i for i in range(1, triples+1) for _ in range(3)]
    rng = Random(seed)
    accepted = 0
    while accepted < trials:
        rng.shuffle(sockets)
        blocks = sockets.copy()
        edges = list(zip(blocks[::2], blocks[1::2]))
        def components(skip):
            par = list(range(triples+1))
            def rep(k):
                while par[k] != k:
                    k = par[k]
                return k
            for i, (v, w) in enumerate(edges):
                if i not in skip:
                    par[rep(v)] = rep(w)
            return len({rep(k) for k in range(triples+1)})
        if components(()) != 1:
            continue
        accepted += 1
        bridges = {i for i in range(len(edges)) if components((i,)) > 1}
        pending = set(range(len(edges))) - bridges
        member = {}
        classes = []
        while pending:
            i = min(pending)
            group = {j for j in pending if i == j or components((i, j)) == 2}
            for j in group:
                member[j] = len(classes)
            classes.append(group)
            pending -= group
        full = sum(sum(edges[i].count(v) for i in bridges) == 3
                   for v in range(1, triples+1))
        rank = sum(len(group)-1 for group in classes)
        assert 2*(1 + rank + full) <= triples + 1

        # Classify spoilage by actually switching the two chosen sockets.
        spoils = []
        peers = {v: set() for v in range(len(blocks))}
        for i in range(len(blocks)):
            for j in range(i+1, len(blocks)):
                x, y = i//2, j//2
                if x == y or blocks[i] == blocks[j]:
                    continue
                if x in bridges and y in bridges or x in member and member[x] == member.get(y):
                    ex, ey = edges[x], edges[y]
                    ax, ay = list(ex), list(ey)
                    ax[i%2], ay[j%2] = ay[j%2], ax[i%2]
                    edges[x], edges[y] = ax, ay
                    if components(()) > 1:
                        spoils.append((i,j))
                        peers[i].add(j)
                        peers[j].add(i)
                    edges[x], edges[y] = ex, ey
        for g in classes:
            ends = {i for i in peers if i//2 in g}
            while ends:
                i = min(ends)
                clique = {i} | (peers[i] & ends)
                assert len(clique) == len(g)
                assert all(peers[j] == clique - {j} for j in clique)
                ends -= clique
        if triples == 17 and len(bridges) <= 9 and all(len(g) <= 6 for g in classes):
            for s in range(3, 9):
                side = set(rng.sample(range(1, 18), s))
                lost = sum((blocks[i] in side) != (blocks[j] in side) for i,j in spoils
                           if blocks[i] and blocks[j])
                assert lost <= damage(s, len(bridges), 6)


if __name__ == '__main__':
    for size in (5, 9, 17):
        sample(size, 35, size+817)
    print('Verified across-shore bounds', verify())
