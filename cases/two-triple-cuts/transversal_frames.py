"""Resolve every balanced transversal split of three three-socket blocks."""

from itertools import permutations, product


TRIPLES = tuple(product(range(3), repeat=3))
SOCKETS = tuple((a, 3+b, 6+c) for a, b, c in TRIPLES)
FRAMES = tuple(sum(1 << (9*a+3*b+c) for a, b, c in zip(range(3), p, q))
               for p in permutations(range(3)) for q in permutations(range(3)))
STARS = tuple(sum(1 << i for i, triple in enumerate(SOCKETS) if point in triple)
              for point in range(9))
PARITY = tuple(sum(1 << i for i, triple in enumerate(SOCKETS)
                   if len(set(triple) & set(marked)) % 2 == 1)
               for marked in SOCKETS)


class Components:
    def __init__(self, size):
        self.parents = list(range(size))

    def label(self, x):
        while self.parents[x] != x:
            self.parents[x] = self.parents[self.parents[x]]
            x = self.parents[x]
        return x

    def merge(self, x, y):
        self.parents[self.label(x)] = self.label(y)


def opened_classes(size, matching, outside, sockets):
    """All connected components must meet at least one socket."""
    graph = Components(size)
    for a, b in matching:
        graph.merge(a, b)
    for a, b, c in outside:
        graph.merge(a, b)
        graph.merge(a, c)
    rel = tuple(graph.label(x) for x in sockets)
    if set(rel) != {graph.label(x) for x in range(size)}:
        raise ValueError("An external component misses all three marked blocks")
    return rel


def forbidden_triples(rel):
    """A new triple is forbidden exactly when it is a union of full classes."""
    if len(rel) != 9:
        raise ValueError("Expected nine sockets")
    classes = {c: sum(1 << i for i, d in enumerate(rel) if c == d) for c in rel}
    bad = 0
    for i, triple in enumerate(SOCKETS):
        mask = sum(1 << u for u in triple)
        if all(not (c & mask) or (c & mask) == c for c in classes.values()):
            bad |= 1 << i
    return bad


def all_color_frames(relations):
    """Return the joint forbidden triples and every simultaneous success."""
    blocked = 0
    for rel in relations:
        blocked |= forbidden_triples(rel)
    return blocked, tuple(frame for frame in FRAMES if not frame & blocked)
