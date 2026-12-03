"""Count chosen edges in a two-edge-cut class of a connected pairing."""
from collections import Counter
from functools import cache
from math import comb
from repair_distribution import connected, pairings, bridge_counts


@cache
def piece(root, triples):
    """Two ordered outgoing sockets in an internally connected piece."""
    same = 6 * triples * connected((0, root + 1, 0, triples - 1)) if triples else 0
    distinct = (9 * triples * (triples - 1) * connected((0, root, 2, triples - 2))
                if triples >= 2 else 0)
    return same + distinct


@cache
def tail(triples, pieces):
    if not pieces:
        return int(not triples)
    return sum(comb(triples, j) * piece(0, j) * tail(triples - j, pieces - 1)
               for j in range(1, triples + 1))


def marked(triples, length):
    oriented = sum(comb(triples, j) * piece(1, j) * tail(triples - j, length - 1)
                   for j in range(1, triples + 1))
    assert length >= 2 and oriented % 2 == 0
    return oriented // 2


def direct(triples):
    degrees = [1] + [3] * triples
    sockets = [i for i, d in enumerate(degrees) for _ in range(d)]
    tally = Counter()

    def components(edges, skip):
        par = list(range(len(degrees)))
        def rep(a):
            while par[a] != a:
                a = par[a]
            return a
        for j, (a, b) in enumerate(edges):
            if j not in skip:
                par[rep(a)] = rep(b)
        return len({rep(i) for i in range(len(degrees))})

    def visit(rest, edges):
        if rest:
            for j in range(1, len(rest)):
                visit(rest[1:j] + rest[j + 1:], edges + [(rest[0], rest[j])])
        elif components(edges, ()) == 1:
            live = {i for i in range(len(edges)) if components(edges, (i,)) == 1}
            while live:
                e = min(live)
                group = {j for j in live if j == e or components(edges, (e, j)) == 2}
                live -= group
                for length in range(2, len(group) + 1):
                    tally[length] += comb(len(group), length)
    visit(sockets, [])
    for length in range(2, (triples + 1) // 2 + 2):
        assert marked(triples, length) == tally[length]


def damage(triples, bridges, series_cap):
    degree = max(series_cap - 1, bridges - 1)
    saved = min(2 * (triples - t) * (degree - series_cap + 1) + 8 * comb(t, 2)
                for t in range(triples + 1))
    h = 17 - bridges
    return min((bridges - 1) ** 2 + min(series_cap * h, h * (h + 1)),
               3 * degree * triples - saved)


def check(four, five, ordinary, total, margin):
    cap = 9
    bridge_high = sum(w for b, w in bridge_counts((0, 1, 0, 17)).items() if b > cap)
    classes = {}
    for length in range(9, 1, -1):
        classes[length] = marked(17, length) - sum(comb(j, length) * w for j, w in classes.items())
        assert classes[length] >= 0
    series_high = sum(w for j, w in classes.items() if j > 6)
    weak = 0
    for a in range(3, 15):
        b = 17 - a
        bound = max(damage(min(a, b), h, 6) for h in range(1, cap + 1))
        for i, x in bridge_counts((0, 1, 0, a)).items():
            for j, y in bridge_counts((0, 0, 0, b)).items():
                repairs = 9 * a * b - (2 * i - 1) * 2 * j
                if repairs < max(4 * bound + four, 5 * bound + five, ordinary) or repairs + 3*b - 2*j < total:
                    weak += comb(17, a) * x * y
    assert 51 * 1000000 * (weak + bridge_high + series_high) < 2 * margin * pairings(52)
    print(f'Four protected: {four}, five protected: {five}, ordinary: {ordinary}, with singleton: {total}')
    print(f'Weak {weak}, high bridges {bridge_high}, high classes {series_high}')


if __name__ == '__main__':
    direct(1)
    direct(3)
    check(108, 24, 348, 384, 25200)
