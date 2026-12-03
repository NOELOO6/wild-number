"""Check the complete small-blocker census against the labeled families in Lean."""

from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import re
import sys

POINTS = range(9)
TRIPLES = sorted(sum(1 << i for i in t) for t in combinations(POINTS, 3))
OUTSIDE_PIVOT = [t for t in TRIPLES if t < 256]
PARTITIONS = [(a, b, 511 ^ a ^ b) for a, b in combinations(TRIPLES, 2)
              if a & b == 0 and b < (511 ^ a ^ b)]
assert len(PARTITIONS) == 280


def decode_pivot(graph, picked):
    family = {256 | (1 << i) | (1 << j) for i, j in combinations(range(8), 2)
              if not graph & (1 << (j * (j - 1) // 2 + i))}
    return family | {t for i, t in enumerate(OUTSIDE_PIVOT) if picked & (1 << i)}


class Family:
    def __init__(self, triples):
        self.triples = triples
        degrees = [sum(bool(t & (1 << i)) for t in triples) for i in POINTS]
        self.pairs = [[sum(t & ((1 << i) | (1 << j)) == ((1 << i) | (1 << j))
                           for t in triples) for j in POINTS] for i in POINTS]
        self.profiles = [(degrees[i], tuple(sorted((degrees[j], self.pairs[i][j])
                         for j in POINTS if j != i))) for i in POINTS]
        self.key = tuple(sorted(self.profiles))

    def isomorphic(self, other):
        candidates = [[j for j in POINTS if other.profiles[j] == self.profiles[i]]
                      for i in POINTS]
        order = sorted(POINTS, key=lambda i: len(candidates[i]))
        mapping = {}

        def assign(pos, used):
            if pos == 9:
                return True
            x = order[pos]
            for y in candidates[x]:
                if used & (1 << y):
                    continue
                if any(self.pairs[x][a] != other.pairs[y][mapping[a]] for a in order[:pos]):
                    continue
                agrees = True
                for a, b in combinations(order[:pos], 2):
                    old = (1 << x) | (1 << a) | (1 << b)
                    new = (1 << y) | (1 << mapping[a]) | (1 << mapping[b])
                    if (old in self.triples) != (new in other.triples):
                        agrees = False
                        break
                if agrees:
                    mapping[x] = y
                    if assign(pos + 1, used | (1 << y)):
                        return True
            return False

        return assign(0, 0)


def check(census):
    source = Path(__file__).with_name("BlockerCatalog.lean").read_text()
    encoded = source.split("def families : List Nat :=", 1)[1].split("private def sockets", 1)[0]
    representatives = defaultdict(list)
    hist = Counter()
    for index, code in enumerate(re.findall(r"0x[0-9a-f]+", encoded)):
        mask = int(code, 16)
        assert mask >> 84 == 0
        triples = {t for i, t in enumerate(TRIPLES) if mask & (1 << i)}
        essential = set()
        for partition in PARTITIONS:
            hits = triples.intersection(partition)
            assert hits
            if len(hits) == 1:
                essential.update(hits)
        assert essential == triples
        f = Family(triples)
        assert all(not f.isomorphic(g) for _, g in representatives[f.key])
        representatives[f.key].append((index, f))
        hist[len(triples)] += 1
    assert hist == {28: 1, 34: 1, 35: 2, 37: 17, 38: 5, 39: 17, 40: 46, 41: 48, 42: 148}
    found = set()
    total = 0
    for line in census:
        size, graph, picked = map(int, line.split())
        f = Family(decode_pivot(graph, picked))
        assert len(f.triples) == size
        match = [i for i, g in representatives[f.key] if f.isomorphic(g)]
        assert len(match) == 1
        found.add(match[0])
        total += 1
    assert total == 6428 and len(found) == sum(hist.values())
    print("Minimal blocking families by size", dict(sorted(hist.items())))
    print("Reconciled all 6,428 pivot leaves; 137 types through size 41 and 285 through 42.")


if __name__ == "__main__":
    check(sys.stdin)
