"""Exact census of the team quotients and replay of the integer prices."""
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
TEAMS = range(8)
P = [tuple(map(int, line)) for line in (HERE / "quotients.txt").read_text().splitlines()]
INDEX = {p: i for i, p in enumerate(P)}
FIXED = [sum(i == v for i, v in enumerate(p)) for p in P]
EDGES = [(i, j) for i in TEAMS for j in range(i, 8)]
USED = [[k for k, (i, j) in enumerate(EDGES) if p[i] == j] for p in P]
CAPACITY = [1 if i == j else 2 for i, j in EDGES]
PROFILES = [((14, 0, 0, 0, 1), 8), ((13, 0, 2, 0, 0), 4),
            ((13, 1, 0, 1, 0), 2), ((13, 1, 0, 1, 0), 6),
            ((12, 2, 1, 0, 0), 2), ((12, 2, 1, 0, 0), 4), ((11, 4, 0, 0, 0), 2)]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def score_rows():
    table = [0] * 65536
    lengths = []
    for q, p in enumerate(P):
        pairs = [(x, p[x]) for x in TEAMS if x < p[x]]
        lengths.append(1 << len(pairs))
        for orientation in range(1 << len(pairs)):
            edges = [(1 << (2*x)) | (1 << (2*x+1)) for x in TEAMS if x == p[x]]
            for i, (x, y) in enumerate(pairs):
                swap = (orientation >> i) & 1
                for v in range(2):
                    edges.append((1 << (2*x+v)) | (1 << (2*y+(v ^ swap))))
            color = 1 << (16*q+orientation)
            for a, b in combinations(edges, 2):
                table[a | b] |= color
            for a, b, c in combinations(edges, 3):
                table[a | b | c] |= color
    rows = []
    for line in (HERE / "designs.txt").read_text().splitlines():
        groups = list(map(int, line))
        require(len(groups) == 16 and groups[0] == 0 and
                [groups.count(i) for i in range(6)] == [1, 3, 3, 3, 3, 3], "layout")
        blocks = [sum(1 << j for j, v in enumerate(groups) if v == i) for i in range(6)]
        bad = 0
        for a, b in combinations(blocks, 2):
            bad |= table[a | b]
        row = bytearray()
        for length in lengths:
            row.append((bad & 65535).bit_count() * (16 // length))
            bad >>= 16
        rows.append(row)
    return rows


def budget(profile, pins):
    edges, hist = CAPACITY.copy(), list(profile)
    for i in pins:
        for e in USED[i]:
            edges[e] -= 1
        hist[FIXED[i]//2] -= 1
    if min(edges + hist) < 0:
        return None
    free = [i for i in range(len(P)) if hist[FIXED[i]//2] and all(edges[e] for e in USED[i])]
    return edges, hist, free


def check_price(rows, costs, weights, pins, remaining):
    edges, hist, free = remaining
    require(len(costs) == 41 and weights and all(w > 0 for _, w in weights), "price dimensions")
    weighted = [(rows[j], w) for j, w in weights]
    den = sum(w for _, w in weights)
    def charge(i):
        return sum(row[i]*w for row, w in weighted)
    excess = max([0] + [charge(i)-sum(costs[e] for e in USED[i])-costs[36+FIXED[i]//2]
                         for i in free])
    upper = (sum(charge(i) for i in pins) + sum(v*w for v, w in zip(edges+hist, costs))
             + sum(hist)*excess)
    require(1000*upper <= 999*16*den, "insufficient winning probability")


def anchors(profile, fixed):
    root = next(i for i, p in enumerate(P) if p[0] == 0 and FIXED[i] == fixed)
    mate = next(j for j in range(1, 8) if P[root][j] == j)
    opts = [i for i in budget(profile, [root])[2] if P[i][0] == mate]
    pairs = {(a, b) for a, b in combinations_with_replacement(opts, 2)
             if budget(profile, [root, a, b]) is not None}
    actions = []
    for tail in permutations(range(1, 8)):
        pi = (0,)+tail
        if pi[mate] == mate and all(pi[P[root][x]] == P[root][pi[x]] for x in TEAMS):
            actions.append({i: INDEX[tuple(pi[P[i][pi.index(x)]] for x in TEAMS)] for i in opts})
    while pairs:
        a, b = min(pairs)
        yield root, a, b
        pairs.difference_update(tuple(sorted((perm[a], perm[b]))) for perm in actions)


def main():
    require(len(P) == len(INDEX) == 764 and
            set(P) == {p for p in permutations(TEAMS) if all(p[p[x]] == x for x in TEAMS)},
            "quotient census")
    require(set(PROFILES) == {(h, 2*j) for h in product(range(16), range(5), range(3), range(2), range(2))
            if sum(h) == 15 and sum(i*v for i, v in enumerate(h)) == 4
            for j in range(1, 5) if h[j]}, "fixed-team profiles")
    data = {}
    for line in (HERE / "prices.txt").read_text().splitlines():
        tag, prices, pack = [list(map(int, col.split())) for col in line.split("|")]
        require(len(pack) % 2 == 0 and tuple(tag) not in data, "price record")
        data[tuple(tag)] = prices, list(zip(pack[::2], pack[1::2]))
    rows = score_rows()
    seen = set()
    def check(k, pins):
        remaining = budget(PROFILES[k][0], pins)
        require(remaining is not None, "negative residual")
        _, hist, opts = remaining
        if any(h and all(FIXED[i] != 2*j for i in opts) for j, h in enumerate(hist)):
            return
        tag = (k, *pins[1:])
        if tag in data:
            check_price(rows, *data[tag], pins, remaining)
            seen.add(tag)
            return
        require(len(pins) == 3, "missing child certificate")
        choices = [[i for i in opts if P[i][u] == u] for u in TEAMS
                   if all(P[i][u] != u for i in pins)]
        for i in min(choices, key=len):
            check(k, [*pins, i])
    for k, (hist, f) in enumerate(PROFILES):
        for pins in anchors(hist, f):
            check(k, list(pins))
    require(seen == set(data), "unused certificates")
    print(f"{len(rows)} layouts, {len(seen)} price certificates, all profiles pass at 1/1000")


if __name__ == "__main__":
    main()
