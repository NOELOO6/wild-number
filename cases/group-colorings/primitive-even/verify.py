"""Conjugacy closures, exact root-edge cover, and ternary edge certificates."""
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def closure(rep, generators):
    seen = {rep}
    todo = [rep]
    actions = [(g, tuple(g.index(x) for x in range(len(g)))) for g in generators]
    while todo:
        p = todo.pop()
        for g, inv in actions:
            q = tuple(g[p[x]] for x in inv)
            if q not in seen:
                seen.add(q)
                todo.append(q)
    return seen


def can_cover(maps, first):
    n = len(first)
    hits = [[0]*n for _ in range(n)]
    for i, p in enumerate(maps):
        for x, y in enumerate(p):
            hits[x][y] |= 1 << i
    full = (1 << len(maps))-1
    allowed = []
    for p in maps:
        conflict = 0
        for x, y in enumerate(p):
            conflict |= hits[x][y]
        allowed.append(full ^ conflict)

    def search(live, pending):
        if not pending:
            return True
        x = min(pending, key=lambda v: (hits[0][v] & live).bit_count())
        choices = hits[0][x] & live
        while choices:
            low = choices & -choices
            choices ^= low
            if search(live & allowed[low.bit_length()-1], pending-{x}):
                return True
        return False

    return search(allowed[maps.index(first)], set(range(1, n))-{first[0]})


def main():
    spectra = {}
    for line in (HERE / "classes.txt").read_text().splitlines():
        kind, *values = line.split()
        v = tuple(map(int, values))
        if kind == "group":
            key = v
            spectra[key] = [], []
        elif kind == "generator":
            spectra[key][0].append(v)
        elif kind == "class":
            spectra[key][1].append((v[0], v[1:]))
    rows = {int(s): list(map(int, v)) for s, v in
            [line.split() for line in (HERE / "edge-weights.txt").read_text().splitlines()]}
    require(set(spectra) == {(22, 2), (40, 1), (40, 2), (40, 5)}, "catalogue groups")
    for (n, index), (gens, classes) in spectra.items():
        all_maps = set()
        for size, rep in classes:
            part = closure(rep, gens)
            require(len(part) == size and part.isdisjoint(all_maps), "conjugacy class size")
            all_maps.update(part)
        require(all(all(p[x] != x and p[p[x]] == x for x in range(n)) for p in all_maps),
                "fixed-point-free partners")
        if n == 22:
            require(len(all_maps) == 1386 and len(classes) == 1, "Mathieu class")
            require(not can_cover(sorted(all_maps), classes[0][1]), "Mathieu palette")
        else:
            values = rows[index]
            edges = list(combinations(range(n), 2))
            require(len(values) == len(edges) and sum(values) % 3 == 1, "total weight")
            wt = dict(zip(edges, values))
            require(all(sum(wt[x, y] for x, y in enumerate(p) if x < y) % 3 == 0
                        for p in all_maps), "matching weight")
        print(f"PrimitiveGroup({n},{index}): {len(all_maps)} involutions, no palette")


if __name__ == "__main__":
    main()
