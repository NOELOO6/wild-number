"""Independent replay of the explicit two-block trap and its 42 full repairs."""

from ast import literal_eval
from itertools import combinations
from pathlib import Path
import json
import re


def read_witness(filename="TwoBlockTrap.lean"):
    file = Path(__file__).with_name(filename).read_text()
    raw = file.split("private def rows : Array (Array Nat) := ", 1)[1].split("def paint ", 1)[0]
    triangle = json.loads(raw.replace("#", "").strip())
    blocks = literal_eval(re.search(r"def layout : List \(List V\) := (\[.*\])", file)[1])
    assert tuple(map(len, triangle)) == tuple(reversed(range(52)))
    assert all(len(t) == 3 for t in blocks) and sorted(sum(blocks, [])) == list(range(51))
    colors = [[] for _ in range(51)]
    for x, row in enumerate(triangle):
        for y, c in enumerate(row, x+1):
            colors[c].append((x,y))
    for mat in colors:
        assert sorted(v for edge in mat for v in edge) == list(range(52))
    return colors, blocks


def components(blocks, mat, remove=None):
    # Rebuild the contracted graph directly, optionally deleting a matching edge.
    labels = [17]*52
    for i,t in enumerate(blocks):
        for x in t:
            labels[x] = i
    group = list(range(18))
    def root(i):
        while group[i] != i:
            i = group[i]
        return i
    for e, (u,v) in enumerate(mat):
        if e != remove:
            group[root(labels[u])] = root(labels[v])
    return {frozenset(i for i in range(18) if root(i) == root(j)) for j in range(18)}


def repair_census(colors,layout):
    roots = {}
    for c,mat in enumerate(colors):
        m = next(x for x,y in mat if y == 51)
        for x,y in mat:
            if y != 51:
                roots.setdefault(frozenset((m,x,y)),set()).add(c)
    assert len(roots) == 1261 and roots[frozenset(layout[0])] == {0}
    assert all(frozenset(t) not in roots for t in layout[1:])
    ends = set(range(18))
    old = [components(layout,mat) for mat in colors]
    assert old[0] == {frozenset((0,17)),frozenset(ends-{0,17})}
    assert old[9] == {frozenset((1,2)),frozenset(ends-{1,2})}
    assert [c for c,v in enumerate(old) if len(v)>1] == [0,9]
    # Independent bridge test by deletion. A deleted loop never raises the
    # component count; parallel edges remain available individually.
    mark_count = 0
    labels = {u:i for i,t in enumerate(layout) for u in t}
    labels[51] = 17
    for c,mat in enumerate(colors):
        tips = [0]*18
        for e,(x,y) in enumerate(mat):
            if len(components(layout,mat,e)) == len(old[c]):
                tips[labels[x]] += 1
                tips[labels[y]] += 1
        if c == 0 or c != 9 and tips[0] == 0:
            mark_count += sum(n == 0 for n in tips[1:17])
        if c == 9:
            assert tips[1] == tips[2] == 3
    assert mark_count == 0
    single_labels = len([1 for labs in roots.values() if len(labs)==1])
    print("Distinct and singly labeled rooted triples",len(roots),single_labels)
    print("Initial failed colors 0 and 9; marked incidences", mark_count)

    for i in (1,2):
        frame = set(layout[0]+layout[i])
        trapped = [five for five in combinations(frame,5)
                   if all(frozenset(t) in roots for t in combinations(five,3))]
        eight,all_lost=0,0
        for x in range(3):
            for y in range(3):
                new=[t.copy() for t in layout]
                new[0][x],new[i][y]=new[i][y],new[0][x]
                eight+=all(len(components(new,colors[c]))==1 for c in (0,9))
                all_lost+=any(frozenset(t) in roots for t in (new[0],new[i]))
        assert not trapped and sum(t<=frame for t in roots)==10
        assert eight == 8 and all_lost == 9
        print("Window",i,"repairs of old failures",eight,"rooted failures",all_lost,
              "closed five-subsystems",trapped)

    wins=0; clean=0; sample=None
    assert sum(t<=set(range(9)) for t in roots)==19
    tri = [set(a) for a in combinations(range(9),3)]
    for a in tri:
        for b in tri:
            if a & b or not sorted(a)<sorted(b):
                continue
            c=set(range(9))-a-b
            if not sorted(b)<sorted(c):
                continue
            clean += all(frozenset(t) not in roots for t in (a,b,c))
            layout2=[sorted(a),sorted(b),sorted(c)]+layout[3:]
            if all(len(components(layout2,m))==1 for m in colors):
                wins+=1
                if sample is None:
                    sample=layout2[:3]
    assert clean==128
    assert wins==42 and sample==[[0,1,3],[2,4,6],[5,7,8]]
    print("Fully connected nine-point splits",wins,"first",sample)


def nine_point_counts(colors, layout, indices):
    sockets = frozenset(v for i in indices for v in layout[i])
    triples = {frozenset(t) for t in combinations(sockets, 3)}
    blocks = [(v,) for v in sorted(sockets)]
    blocks.extend(block for i, block in enumerate(layout) if i not in indices)
    blocks.append((51,))
    index = {v: i for i, block in enumerate(blocks) for v in block}
    rooted = set()
    bad = set()
    for matching in colors:
        parent = list(range(len(blocks)))

        def representative(i):
            while parent[i] != i:
                i = parent[i]
            return i

        for x, y in matching:
            parent[representative(index[x])] = representative(index[y])
        classes = {representative(i): set() for i in range(len(blocks))}
        for v in sockets:
            classes[representative(index[v])].add(v)
        assert all(classes.values())
        for t in triples:
            if all(piece.isdisjoint(t) or piece <= t for piece in classes.values()):
                bad.add(t)
        mate = next(x for x, y in matching if y == 51)
        if mate in sockets:
            rooted.update(frozenset((mate,x,y)) for x,y in matching if x in sockets and y in sockets)
    assert rooted <= bad
    good = triples - bad
    pairs = sum(sockets - a - b in good for a,b in combinations(good,2) if a.isdisjoint(b))
    assert pairs % 3 == 0
    return len(bad-rooted), len(rooted), pairs//3


def check_other_frames(colors, layout):
    # Coarse connectivity requires the planted block and at least one block
    # from the opposite component of color 9. Each such choice suffices here.
    frames = {indices: nine_point_counts(colors, layout, indices)
              for indices in combinations(range(len(layout)), 3)
              if 0 in indices and (1 in indices or 2 in indices)}
    assert len(frames) == 29 and frames[0,1,2] == (17,19,42)
    assert sum(extra <= 12 for extra, _, _ in frames.values()) == 8
    assert min(extra for extra, _, _ in frames.values()) == 6
    assert frames[0,1,6] == (6,13,129)
    print("Nine-point frames meeting the twelve-additional-triple bound: 8 of 29; minimum 6")


if __name__ == "__main__":
    colors, layout = read_witness()
    repair_census(colors, layout)
    check_other_frames(colors, layout)
