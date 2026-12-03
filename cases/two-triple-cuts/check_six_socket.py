#!/usr/bin/env python3
"""Independently test the six-socket crossing and short persistence criteria."""
from collections import Counter
from itertools import combinations
from random import Random


def all_matchings(vertices):
    if not vertices:
        yield ()
        return
    head, *tail = vertices
    for index, other in enumerate(tail):
        for rest in all_matchings(tail[:index] + tail[index + 1:]):
            yield ((head, other),) + rest


def components(size, matching, blocks):
    parents = list(range(size))

    def find(x):
        while parents[x] != x:
            x = parents[x]
        return x

    for a, b in matching:
        parents[find(b)] = find(a)
    for block in blocks:
        for x in block[1:]:
            parents[find(x)] = find(block[0])
    return [find(x) for x in range(size)]


def partitions(prefix=()):
    if len(prefix) == 6:
        yield prefix
        return
    for color in range(2 + max(prefix, default=-1)):
        yield from partitions((*prefix, color))


left = (0, 1, 2)
right = (3, 4, 5)
universe = set(range(6))
splits = tuple((set((0, *pair)), universe - {0, *pair})
               for pair in combinations(range(1, 6), 2))


def connected_split(classes, a, b):
    return any(classes[x] == classes[y] for x in a for y in b)


def check_matching(size, matching):
    """Use a singleton root and (size-1)/3 ordinary triples."""
    others = [tuple(range(i, i + 3)) for i in range(6, size - 1, 3)]
    opened = components(size, matching, others)
    # Only frames with every remaining component incident to the sockets.
    if set(opened) != set(opened[:6]):
        return 0, 0, 0
    for a, b in splits:
        graph = components(size, matching, [*others, tuple(a), tuple(b)])
        assert (len(set(graph)) == 1) == connected_split(opened, a, b)
    old = components(size, matching, [*others, left, right])
    if len(set(old)) != 2 or old[0] == old[3]:
        return 10, 0, 0
    assert len(set(old[:6])) == 2
    size_by_group = Counter(old[i] for i in range(0, size - 1, 3))
    small, large = sorted(size_by_group, key=size_by_group.get)
    if size_by_group[small] > 2 or size_by_group[small] == size_by_group[large]:
        return 10, 0, 0
    partner = dict((*matching, *((y, x) for x, y in matching)))
    stays = 0
    total = 0
    for u in left:
        for v in right:
            a = tuple(x if x != u else v for x in left)
            b = tuple(x if x != v else u for x in right)
            graph = components(size, matching, [*others, a, b])
            total += 1
            if len(set(graph)) != 1:
                stays += 1
                anchor, tip = (left, u) if old[0] == small else (right, v)
                x, y = (x for x in anchor if x != tip)
                assert partner[x] == y
    return 10, total, stays


def main():
    forbidden_census = Counter()
    for classes in partitions():
        forbidden = sum(not connected_split(classes, a, b) for a, b in splits)
        forbidden_census[forbidden] += 1
        sizes = Counter(Counter(classes).values())
        unions = sizes[1] * (sizes[1] - 1) * (sizes[1] - 2) // 6
        unions += sizes[1] * sizes[2] + sizes[3]
        assert unions == 2 * forbidden
        if connected_split(classes, left, right):
            entries = set()
            for u in left:
                for v in right:
                    a = [v if x == u else x for x in left]
                    b = [u if x == v else x for x in right]
                    if not connected_split(classes, a, b):
                        entries.add((u, v))
            assert len(entries) == forbidden
            if forbidden == 4:
                paired, = (cl for cl, n in Counter(classes).items() if n == 2)
                a, = (x for x in left if classes[x] == paired)
                b, = (y for y in right if classes[y] == paired)
                assert entries == {(u, v) for u in left for v in right
                                   if (u == a) != (v == b)}
            for i, j in entries:
                for k in set(right) - {j}:
                    for l in set(left) - {i}:
                        assert (i, k) not in entries or (l, j) not in entries
    assert sum(forbidden_census.values()) == 203
    assert sorted(forbidden_census) == [0, 1, 2, 4, 10]
    print('All 203 six-socket partitions:', sorted(forbidden_census.items()))
    rng = Random(510017)
    for size in (10, 16, 22):
        if size == 10:
            samples = all_matchings(list(range(size)))
        else:
            def sampled():
                for _ in range(2500):
                    row = rng.sample(range(size), size)
                    yield tuple(zip(row[::2], row[1::2]))
            samples = sampled()
        counts = Counter()
        for matching in samples:
            splits_checked, moves, stays = check_matching(size, matching)
            counts.update(samples=1, splits=splits_checked, moves=moves, persistent=stays)
        assert counts['moves'] > 0 and counts['persistent'] > 0
        print(f'{size} points:', dict(counts))


if __name__ == '__main__':
    main()
