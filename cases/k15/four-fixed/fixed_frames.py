"""List fixed-color frames of a 16-vertex involution fixing four points.

An edge word goes clockwise starting at vertex zero of each component.
The attached parity is the xor of the edge orientations between the rings.
In moved mode the designated vertex of the first component is ring zero.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
import sys

COLORS = range(3)
NAMES = tuple(permutations(COLORS))
SHAPES = [(6,), (4, 2), (3, 3), (2, 2, 2)]

@lru_cache(None)
def words(n):
    return tuple(w for w in product(COLORS, repeat=n)
                 if all(w[i-1] != w[i] for i in range(n)))

@lru_cache(None)
def normalize(word, marked):
    n = len(word)
    # Reverse around vertex zero; edge zero then becomes the last edge.
    return min(tuple((w+w)[i:i+n]) for w in (word,word[::-1])
               for i in (range(1) if marked else range(n)))

@lru_cache(None)
def components(n, marked):
    return sorted({(normalize(w, marked), p) for w in words(n)
                   for p in ([1] if n == 2 else range(2))})

def key(parts, moved):
    keys = []
    for perm in NAMES:
        images = [(normalize(tuple(perm[c] for c in w), moved and i == 0), p)
                  for i,(w,p) in enumerate(parts)]
        if moved:
            keys.append((images[0], *sorted(images[1:])))
        else:
            keys.append(tuple(sorted(images)))
    return min(keys)

def frames(moved):
    found = set()
    for shape in SHAPES:
        for lengths in set(permutations(shape)) if moved else [shape]:
            for parts in product(*(components(n, moved and i == 0)
                                   for i,n in enumerate(lengths))):
                found.add(key(parts, moved))
    return sorted(found)

def matching_rows(frame):
    """Internal ring edge has the unique color absent at that ring."""
    rows = [[] for _ in COLORS]
    start = 0
    for word, odd in frame:
        n = len(word)
        for i, c in enumerate(word):
            a, b = start + i, start + (i+1)%n
            phase = odd if i == n-1 else 0
            for x in range(2):
                rows[c].append(tuple(sorted((4+2*a+x,4+2*b+(x^phase)))))
            missing, = set(COLORS)-{word[i-1],c}
            rows[missing].append((4+2*a,5+2*a))
        start += n
    assert start == 6
    assert all(sorted(v for edge in row for v in edge) == list(range(4,16)) for row in rows)
    assert len(set(e for row in rows for e in row)) == 18
    return rows

if __name__ == '__main__':
    if any(v not in ('moved','edges') for v in sys.argv[1:]):
        raise SystemExit('Usage: fixed_frames.py [moved] [edges]')
    moved = 'moved' in sys.argv[1:]
    atlas = frames(moved)
    for frame in atlas:
        rows = matching_rows(frame)
        if 'edges' in sys.argv[1:]:
            print(*[(1<<a) | (1<<b) for row in rows for a,b in row])
            continue
        print(' '.join(''.join(map(str,w)) + '/' + str(p) for w,p in frame))
    counts = Counter(tuple(sorted((len(w) for w,p in f), reverse=True)) for f in atlas)
    print(f'{len(atlas)} frames; '+str(sorted(counts.items())), file=sys.stderr)
