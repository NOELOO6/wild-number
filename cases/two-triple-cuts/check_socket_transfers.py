"""Independently check conditional bridge removal by enumerating ordinary triple refinements."""
from cut_transfer import rooted
from socket_transfers import still_connected, transfer_table
from check_conditional import components, matchings, partitions as layouts
from itertools import combinations

def small_tables():
    for parts in rooted(5):
        c, d = matchings(parts)
        pts = [i for i in range(10) if i != 1]
        oldnew = 0
        true = 0
        for blocks in layouts(pts):
            if len(components((2, *blocks), c)) != 2:
                continue
            d0 = len(components((2, *blocks), d))
            for i, j in combinations(pts, 2):
                m = 1 << i | 1 << j
                changed = [t ^ m if (m & t).bit_count() == 1 else t for t in blocks]
                if len(components((2, *changed), c)) != 1:
                    continue
                for before, after in zip(blocks, changed):
                    if before != after and all((e & (after | 2) in (0, e) for e in d)):
                        oldnew += 1
                if d0 == 1 and len(components((2, *changed), d)) == 2:
                    true += 1
        v = transfer_table(parts)[1][1]
        assert true <= v == oldnew, (parts, true, v, oldnew)
        print(parts, true, v)

def check_edge(u, v, mark, cross):
    sizes = (u, v)
    cells = [list(range(u)), list(range(u, u + v))]
    s = [c.copy() for c in cells]
    root = u + v
    matching = []
    if mark >= 0:
        matching.append((s[mark].pop(), root))
    if min((len(c) for c in s)) < cross or any(((len(c) - cross) % 2 for c in s)):
        return 0
    for j in range(cross):
        matching.append((s[0].pop(), s[1].pop()))
    for cell in s:
        while cell:
            matching.append((cell.pop(), cell.pop()))
    selected = {}
    for e, (i, j) in enumerate(matching):
        if root in (i, j):
            continue
        a = int(i >= u)
        b = int(j >= u)
        selected[a, b] = e
        selected[b, a] = e
    rows = [1 << a | 1 << b for a, b in matching]
    for (one, two), removed in selected.items():
        row = rows[:removed] + rows[removed + 1:]
        num = 0
        for a in layouts(cells[0]):
            for b in layouts(cells[1]):
                blocks = (*a, *b) if mark < 0 else (*a, *b, 1 << root)
                num += len(components(blocks, row)) == 1
        actual = still_connected(u, v, mark, cross, one, two)
        assert num == actual, (u, v, mark, cross, one, two, num, actual)
    return len(selected)
if __name__ == '__main__':
    small_tables()
    tested = 0
    for u, v in [(3, 0), (6, 0), (9, 0), (3, 3), (6, 3), (6, 6), (9, 3), (9, 6)]:
        for mark in (-1, 0, 1):
            if mark == 1 and (not v):
                continue
            for cross in range(min(u, v) + 1):
                tested += check_edge(u, v, mark, cross)
    print(tested, 'edge fixtures')
