"""Emit representatives for the five fixed colors on the five exchanged vertex pairs."""
from itertools import combinations, permutations, product
import sys

RINGS = range(5)

def edge(a, b):
    return (1 << a) | (1 << b)

def fixed(c):
    return {edge(5, c), edge((c+1)%5, (c-1)%5), edge((c+2)%5, (c-2)%5)}

def relabel(mask, permutation):
    return sum(1 << permutation[x] for x in range(len(permutation)) if mask >> x & 1)

def check_six_points():
    def rows(c):
        others = sorted(set(RINGS) - {c})
        for i in range(1, 4):
            a, b = others[0], others[i]
            d, e = set(others) - {a, b}
            yield frozenset((edge(5, c), edge(a, b), edge(d, e)))

    proper = {frozenset(m) for m in product(*(rows(c) for c in RINGS))
              if len(set.union(set(), *m)) == 15}
    images = set()
    for p in permutations(RINGS):
        q = p + (5,)
        images.add(frozenset(frozenset(relabel(e, q) for e in fixed(c)) for c in RINGS))
    assert len(proper) == 6 and images == proper

def moving_rows(c):
    rings = sorted(set(RINGS) - {c})
    for j in range(1, 4):
        a, b = rings[0], rings[j]
        d, e = sorted(set(rings) - {a, b})
        for h, k in product(range(2), repeat=2):
            row = {edge(6+2*c, 7+2*c)}
            for u, v, shift in ((a, b, h), (d, e, k)):
                row.update(edge(6+2*u+i, 6+2*v+(i^shift)) for i in range(2))
            yield frozenset(row)

def enumerate_frames(options, used=frozenset(), indices=()):
    if len(indices) == 5:
        yield indices
        return
    for i, row in enumerate(options[len(indices)]):
        if used.isdisjoint(row):
            yield from enumerate_frames(options, used | row, indices+(i,))

def permitted_color_permutations(moved):
    # At a moving deletion none of the six fixed vertices is distinguished.
    # Enumerate their actual relabelings before using the induced color action.
    factors = [fixed(c) for c in RINGS]
    names = set()
    for p in permutations(range(6)):
        if not moved and p[5] != 5:
            continue
        images = [{relabel(e, p) for e in row} for row in factors]
        if any(row not in factors for row in images):
            continue
        names.add(tuple(factors.index(row) for row in images))
    if moved:
        assert names == set(permutations(RINGS))
        names = {p for p in names if p[0] == 0}
    assert len(names) == (24 if moved else 20)
    return sorted(names)


def actions(options, moved):
    result = []
    for perm in permitted_color_permutations(moved):
        for mask in range(16):
            shifts = [0] + [(mask >> i) & 1 for i in range(4)]
            p = list(range(6)) + [6 + 2*perm[r] + (i^shifts[r]) for r in RINGS for i in range(2)]
            send = [[options[perm[c]].index(frozenset(relabel(e, p) for e in row))
                     for row in options[c]] for c in RINGS]
            result.append((perm, send))
    return result

def main():
    if sys.argv[1:] not in ([], ["moved"]):
        raise SystemExit("Usage: fixed_frames.py [moved]")
    moved = bool(sys.argv[1:])
    check_six_points()
    options = [list(moving_rows(c)) for c in RINGS]
    all_frames = set(enumerate_frames(options))
    assert len(all_frames) == 37248
    group = actions(options, moved)
    seen = set()
    count = 0
    for frame in sorted(all_frames):
        if frame in seen:
            continue
        print(*frame)
        count += 1
        for perm, send in group:
            image = [0]*5
            for c in RINGS:
                image[perm[c]] = send[c][frame[c]]
            seen.add(tuple(image))
    assert seen == all_frames and count == (108 if moved else 140)
    print(f"Checked 6 fixed-point factorizations, 37,248 frames and {count} representatives.", file=sys.stderr)

if __name__ == "__main__":
    main()
