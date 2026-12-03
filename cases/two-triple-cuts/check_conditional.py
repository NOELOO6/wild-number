"""Directly check conditioned cut counts on K9 and connected refinements of small cells."""
from itertools import combinations
from conditional_swaps import costs, refinements
from cut_transfer import rooted

def partitions(points):
    if not points:
        yield ()
        return
    for y, z in combinations(points[1:], 2):
        mask = 1 << points[0] | 1 << y | 1 << z
        for tail in partitions([v for v in points if not mask >> v & 1]):
            yield ((mask,) + tail)

def components(blocks, matching):
    result = list(blocks)
    for edge in matching:
        x = next((i for i, b in enumerate(result) if b & (edge & -edge)))
        y = next((i for i, b in enumerate(result) if b & (edge ^ edge & -edge)))
        if x != y:
            mask = result[x] | result[y]
            result[x] = mask
            result.pop(y)
    return result

def matchings(parts):
    first = []
    second = []
    start = 0
    for k in parts:
        for j in range(k):
            first.append(3 << start + 2 * j)
            second.append(1 << start + 2 * j + 1 | 1 << start + 2 * ((j + 1) % k))
        start += 2 * k
    return (first, second)

def direct(parts):
    c, d = matchings(parts)
    points = [i for i in range(10) if i != 1]
    old = new = 0
    for blocks in partitions(points):
        cc = components((2, *blocks), c)
        if len(cc) != 2:
            continue
        shore = min((mask & ~2 for mask in cc), key=int.bit_count)
        assert shore.bit_count() == 3

        def cut(mask):
            return all((edge & (mask | 2) in (0, edge) for edge in d))
        old += sum((cut(mask) for mask in blocks))
        for u, v in combinations(points, 2):
            flip = 1 << u | 1 << v
            if shore & flip in (0, flip):
                continue
            for block in blocks:
                if block & flip not in (0, flip) and cut(block ^ flip):
                    new += 1
    return (old, new)

def check_cells(u, v, mark, cross):
    cells = [list(range(u)), list(range(u, u + v))]
    root = u + v
    edges = []
    sockets = [x.copy() for x in cells]
    if mark >= 0:
        edges.append(1 << sockets[mark].pop() | 1 << root)
    if any((len(s) < cross or (len(s) - cross) % 2 for s in sockets)):
        return
    for _ in range(cross):
        edges.append(1 << sockets[0].pop() | 1 << sockets[1].pop())
    for s in sockets:
        while s:
            edges.append(1 << s.pop() | 1 << s.pop())
    total = 0
    for a in partitions(cells[0]):
        for b in partitions(cells[1]):
            blocks = (*a, *b, 1 << root) if mark >= 0 else (*a, *b)
            total += len(components(blocks, edges)) == 1
    assert total == refinements(u, v, mark, cross), (u, v, mark, cross, total)
if __name__ == '__main__':
    for parts in rooted(5):
        assert costs(parts, 1) == direct(parts)
    for u, v in [(3, 3), (3, 6), (6, 6), (9, 3), (9, 6)]:
        for mark in (-1, 0, 1):
            for cross in range(min(u, v) + 1):
                check_cells(u, v, mark, cross)
    print('All K9 layouts and swaps, and direct two-cell refinements through fifteen vertices, agree.')
