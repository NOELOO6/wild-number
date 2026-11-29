"""Rebuild the rooted K8 census, matching counts and K32 layout bound."""
from functools import cache
from itertools import combinations, permutations
from math import factorial, lcm, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
DESIGN = "03222133300103300121103222112013"
TEAMS = range(4)
TYPES = [p for p in permutations(TEAMS) if all(p[p[i]] == i for i in TEAMS)]


def matchings(points):
    if not points:
        yield ()
        return
    for i in range(1, len(points)):
        for rest in matchings(points[1:i]+points[i+1:]):
            yield ((points[0], points[i]),)+rest


MATCHINGS = list(matchings(tuple(range(8))))


def check(condition, message):
    if not condition:
        raise ValueError(message)


def catalogue():
    edges = list(combinations(range(8), 2))
    masks = [sum(1 << edges.index(e) for e in m) for m in MATCHINGS]
    through = [[i for i, mask in enumerate(masks) if mask & (1 << x)] for x in range(28)]

    def complete(free, so_far):
        if free == 0:
            yield tuple(sorted(so_far))
            return
        edge = (free & -free).bit_length()-1
        for i in through[edge]:
            if masks[i] & free == masks[i]:
                yield from complete(free ^ masks[i], so_far+[i])

    return set(complete((1 << 28)-1, []))


def action(p, family):
    return tuple(MATCHINGS.index(tuple(sorted(tuple(sorted((p[x], p[y]))) for x, y in MATCHINGS[i])))
                 for i in family)


def block_vectors(matching):
    slots = [[int(DESIGN[0])], list(map(int, DESIGN[1:5]))]
    slots.extend(list(map(int, DESIGN[j:j+3])) for j in range(5, 32, 3))
    ports = [i for i, block in enumerate(slots) for team in block if team == 0]
    labels = list(range(len(slots)))
    if matching is not None:
        for x, y in matching:
            a, b = labels[ports[x]], labels[ports[y]]
            labels = [a if v == b else v for v in labels]
    return tuple(sorted(tuple(sum(slots[j].count(i) for j, v in enumerate(labels) if v == k)
                              if i or matching is None else 0 for i in TEAMS)
                        for k in set(labels)))


@cache
def failure(rows, p):
    # A fixed team contributes an internal matching. A swapped pair contributes a bijection.
    pairings = (1, 0, 1, 0, 3, 0, 15, 0, 105)
    vectors = [(0,)*4]
    raw, connected = [1], [1]
    for mask in range(1, 1 << len(rows)):
        least = mask & -mask
        rest = mask ^ least
        v = tuple(x+y for x, y in zip(vectors[rest], rows[least.bit_length()-1]))
        vectors.append(v)
        count = prod(pairings[v[i]] for i in TEAMS if p[i] == i)
        for i in TEAMS:
            if i < p[i]:
                count *= factorial(v[i]) if v[i] == v[p[i]] else 0
        raw.append(count)
        good = count
        if count:
            s = rest
            while s:
                good -= raw[s]*connected[mask ^ s]
                s = (s-1) & rest
        connected.append(good)
    return raw[-1]-connected[-1], raw[-1]


def profiles():
    for a in range(8):
        for x in range(8-a):
            for y in range(x+1):
                z = 7-a-x-y
                if 0 <= z <= y:
                    yield a, (0, x, y, z)


def weights(identity, v, p):
    moved = [i ^ j for i, j in enumerate(p) if i != j]
    return identity if not moved else v[moved[0]] if len(moved) == 2 else 8-v[moved[0]]


def assignments(w):
    if not any(w):
        yield ()
        return
    for i, n in enumerate(w):
        if n:
            red = list(w)
            red[i] -= 1
            for tail in assignments(red):
                yield (i,)+tail


def main():
    families = [tuple(map(int, row.split())) for row in (HERE/'root-families.txt').read_text().splitlines()]
    bank = [tuple(map(int, row)) for row in (HERE/'root-permutations.txt').read_text().splitlines()]
    check(all(p[0] == 0 and sorted(p) == list(range(8)) for p in bank), "root permutations")
    labeled = catalogue()
    check(len(labeled) == 6240 and len(families) == 7, "K8 census")
    for f in families:
        check(f in labeled, "distinct orbits")
        labeled.difference_update(tuple(sorted(action((0,)+s, f))) for s in permutations(range(1, 8)))
    check(not labeled, "exhaustion")
    fixed = [p for p in TYPES if p[0] == 0]
    moving = [p for p in TYPES if p[0] != 0]
    home = [[failure(block_vectors(m), p) for m in MATCHINGS] for p in fixed]
    other = [failure(block_vectors(None), p) for p in moving]
    den = lcm(*(b for a, b in other), *(b for row in home for a, b in row))
    home = [[a*(den//b) for a, b in row] for row in home]
    other = [a*(den//b) for a, b in other]
    total = 0
    for f in families:
        options = [action(p, f) for p in bank]
        for a, v in profiles():
            cost = sum(weights(a, v, p)*b for p, b in zip(moving, other))
            for types in assignments([weights(a, v, p) for p in fixed]):
                check(any(20*(cost+sum(home[t][m] for t, m in zip(types, q))) <= 19*den
                          for q in options), "uncovered assignment")
                total += 1
    print(f"{total} rooted assignments pass at success probability 1/20.")


if __name__ == "__main__":
    main()
