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

def actions(options):
    result = []
    for a, b in product(range(1, 5), RINGS):
        perm = [(a*c+b)%5 for c in RINGS]
        for c in RINGS:
            assert {relabel(e, perm+[5]) for e in fixed(c)} == fixed(perm[c])
        for mask in range(16):
            shifts = [0] + [(mask >> i) & 1 for i in range(4)]
            p = list(range(6)) + [6 + 2*perm[r] + (i^shifts[r]) for r in RINGS for i in range(2)]
            send = [[options[perm[c]].index(frozenset(relabel(e, p) for e in row))
                     for row in options[c]] for c in RINGS]
            result.append((perm, send))
    return result

def main():
    check_six_points()
    options = [list(moving_rows(c)) for c in RINGS]
    all_frames = set(enumerate_frames(options))
    assert len(all_frames) == 37248
    group = actions(options)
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
    assert count == 140 and seen == all_frames
    print("Checked 6 fixed-point factorizations, 37,248 frames and 140 representatives.", file=sys.stderr)

if __name__ == "__main__":
    main()
