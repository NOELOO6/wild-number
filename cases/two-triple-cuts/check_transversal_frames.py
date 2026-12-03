"""Classify all minimal obstacles and cross-check on a dense concrete coloring."""

from collections import Counter
from itertools import permutations
from random import Random
from transversal_frames import (
    Components, FRAMES, PARITY, SOCKETS, STARS, all_color_frames, opened_classes,
)


def minimal_blockers():
    solutions = set()
    seen = set()

    def search(blocked):
        if blocked in seen:
            return
        seen.add(blocked)
        left = [frame for frame in FRAMES if not frame & blocked]
        if not left:
            single = {frame & blocked for frame in FRAMES}
            if all(1 << i in single for i in range(27) if blocked >> i & 1):
                solutions.add(blocked)
            return
        used = 0
        disjoint = 0
        for frame in left:
            if not frame & used:
                used |= frame
                disjoint += 1
        if blocked.bit_count() + max(disjoint, (len(left) + 3)//4) > 20:
            return
        choices = left[0]
        while choices:
            bit = choices & -choices
            choices -= bit
            search(blocked | bit)

    search(0)
    return solutions


def check_blockers():
    solutions = minimal_blockers()
    counts = Counter(mask.bit_count() for mask in solutions)
    assert counts == {9:9, 11:81, 12:1323, 13:459, 14:3510, 15:1782, 16:54}
    assert {a for a in solutions if a.bit_count() == 9} == set(STARS)
    assert {a for a in solutions if max((a & s).bit_count() for s in STARS) <= 5} == set(PARITY)
    # The lexicographic DFS is independent of labels. Cross-check all
    # returned blockers against the row-value permutations and row swaps.
    changes = (
        lambda a,b,c: (b,a,c), lambda a,b,c: (a,c,b),
        lambda a,b,c: ((a+1)%3,b,c), lambda a,b,c: (2-a,b,c),
    )
    for change in changes:
        images = [1 << (9*x+3*y+z) for a,b,c in SOCKETS
                  for x,y,z in [change(a,b-3,c-6)]]
        assert all(sum(x for i,x in enumerate(images) if mask >> i & 1) in solutions
                   for mask in solutions)
    print("Minimal blocker counts", sorted(counts.items()))
    print("Degree at most five", len(PARITY), "parity blockers")


def direct_connected(size, matching, layout):
    graph = Components(size)
    for a,b in matching:
        graph.merge(a,b)
    for a,b,c in layout:
        graph.merge(a,b)
        graph.merge(b,c)
    return all(graph.label(x) == graph.label(0) for x in range(size))


def direct_small():
    # A nine-point abstract partition can have arbitrary class labels.
    # Compare the local criterion to directly rebuilding each new graph.
    random = Random(94061)
    for _ in range(64):
        relations = []
        for _ in range(random.randrange(1,5)):
            k = random.randrange(2,10)
            relations.append([random.randrange(k) for j in range(9)])
        bad, wins = all_color_frames(relations)
        for frame in FRAMES:
            connected = True
            for rel in relations:
                graph = Components(9)
                for i, c in enumerate(rel):
                    graph.merge(i, rel.index(c))
                for j, (a,b,c) in enumerate(SOCKETS):
                    if frame >> j & 1:
                        graph.merge(a,b)
                        graph.merge(a,c)
                connected &= all(graph.label(i) == graph.label(0) for i in range(9))
            assert connected == (frame in wins)


def check_cyclic_fixture():
    # K52 one-factorization with deletion of its infinity vertex. The
    # 51 remaining vertices form 17 triples and infinity is the root.
    n = 51
    matchings = [((n,c),) + tuple(((c-i)%n,(c+i)%n) for i in range(1,26))
                 for c in range(n)]
    random = Random(20261203)
    best = None
    seen = 0
    # Force T={0,1,50}. A second planted closed six for another color
    # produces a genuine pair obstruction to be repaired at the same time.
    for c in range(2,30):
        edges = [(x,y) for x,y in matchings[c]
                 if not {x,y} & {n,0,1,50}][:3]
        for _ in range(10):
            A = tuple(x for x,y in edges)
            companion = tuple(y for x,y in edges)
            free = sorted(set(range(n)) - set(A+companion+(0,1,50)))
            random.shuffle(free)
            B = tuple(free[:3])
            outside = [companion]+[tuple(free[i:i+3]) for i in range(3,len(free),3)]
            rows = [(0,1,50), A, B]
            sockets = sum(rows, ())
            try:
                rel = [opened_classes(n+1, mat, outside, sockets) for mat in matchings]
            except ValueError:
                continue
            old_fail = sum(not direct_connected(n+1, m, outside+rows) for m in matchings)
            bad, wins = all_color_frames(rel)
            if wins and old_fail >= 2:
                seen += 1
                if best is None:
                    best = (c, old_fail, bad.bit_count(), len(wins))
                    # Fresh DSU for every rebuilt color and every transversal.
                    for frame in FRAMES:
                        new_rows = [tuple(sockets[u] for u in triple)
                                    for j,triple in enumerate(SOCKETS) if frame >> j & 1]
                        check = all(direct_connected(n+1, mat, outside+new_rows)
                                    for mat in matchings)
                        assert check == (frame in wins)
    assert best is not None
    print("Cyclic test fixing all 51 colors", best, "successful input frames", seen)


if __name__ == "__main__":
    check_blockers()
    direct_small()
    check_cyclic_fixture()
