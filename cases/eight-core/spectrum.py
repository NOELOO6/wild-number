"""Check a simultaneous eigenbasis on rooted alternating cycle types."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import factorial, prod
from pathlib import Path
import gzip
import json


def partitions(n, start=1):
    if n == 0:
        yield ()
    for part in range(start, n + 1):
        for tail in partitions(n - part, part):
            yield (part,) + tail


def representative(shape):
    """Reference pairs are (0,1), (2,3), ...; the root is 0."""
    mate = [0] * (2 * sum(shape))
    offset = 0
    for size in shape:
        for i in range(size):
            u = 2 * (offset + i) + 1
            v = 2 * (offset + (i + 1) % size)
            mate[u], mate[v] = v, u
        offset += size
    return mate


def cycle_type(mate):
    lengths, seen = [], set()
    for start in range(0, len(mate), 2):
        if start in seen:
            continue
        i, size = start, 0
        while True:
            seen.add(i & ~1)
            size += 1
            i = mate[i ^ 1]
            if i == start:
                break
        lengths.append(size)
    return (lengths[0], *sorted(lengths[1:]))


def orbit_size(shape):
    k = sum(shape)
    denominator = prod(j**r * factorial(r) for j, r in Counter(shape[1:]).items())
    numerator = factorial(k - 1) * 2**(k - len(shape))
    assert numerator % denominator == 0
    return numerator // denominator


def operators(shapes):
    """Build the transposes of three orbital sums, indexed by pointed types."""
    index = {s: i for i, s in enumerate(shapes)}
    two, root, three = [[Counter() for _ in shapes] for _ in range(3)]
    for i, shape in enumerate(shapes):
        m = representative(shape)
        assert cycle_type(m) == shape
        pairs = [(a, b) for a, b in enumerate(m) if a < b]
        for (a, b), pair in combinations(pairs, 2):
            for c in pair:
                d = m[c]
                new = m.copy()
                new[a], new[d] = d, a
                new[b], new[c] = c, b
                j = index[cycle_type(new)]
                two[j][i] += 1
                if a == 0:
                    root[j][i] += 1
        for edges in combinations(pairs, 3):
            for a, b, c in product(*edges):
                new = m.copy()
                for u, v in ((a, m[b]), (b, m[c]), (c, m[a])):
                    new[u], new[v] = v, u
                three[index[cycle_type(new)]][i] += 1
    return two, root, three


def spectral_bound(k):
    shapes = [(h, *tail) for h in range(1, k+1) for tail in partitions(k-h)]
    count = len(shapes)
    sizes = list(map(orbit_size, shapes))
    assert sum(sizes) == prod(range(1, 2*k, 2)) and sizes[0] == 1
    with gzip.open(Path(__file__).with_name(f'eig{k}.json.gz')) as bank:
        targets, vectors = json.load(bank)
    assert len(vectors) == len(targets) == len(set(map(tuple, targets))) == count
    assert all(len(t) == 3 and all(type(x) is int for x in t) for t in targets)
    assert vectors[-1] == sizes
    assert all(len(v) == count and v[0] == 1 and all(type(x) is int for x in v)
               for v in vectors)
    for a, matrix in enumerate(operators(shapes)):
        for j, row in enumerate(matrix):
            # Verify detailed balance before using the transpose on W v.
            assert all(x*sizes[i] == matrix[i][j]*sizes[j] for i,x in row.items())
            for target, vector in zip(targets, vectors):
                assert sum(x*vector[i] for i,x in row.items()) == target[a]*vector[j]
    return max(Fraction(max(v[j] for v in vectors[:-1]), sizes[j])
               for j,shape in enumerate(shapes) if 1 not in shape)
