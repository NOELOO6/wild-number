"""Rebuild the connected components of all 280 subdivisions on the published coloring."""

from itertools import combinations
from check_two_block_trap import components, nine_point_counts, read_witness


def main():
    colors, layout = read_witness("BlockedNine.lean")
    assert nine_point_counts(colors, layout, (0, 1, 2)) == (17, 27, 0)
    sockets = frozenset(range(9))
    triples = [frozenset(t) for t in combinations(sockets, 3)]
    lost = [0] * len(colors)
    failures = []
    for a, b in combinations(triples, 2):
        c = sockets - a - b
        if len(c) != 3 or sorted(b) >= sorted(c):
            continue
        blocks = [sorted(t) for t in (a, b, c)] + layout[3:]
        failed = [i for i, matching in enumerate(colors)
                  if len(components(blocks, matching)) > 1]
        failures.append(len(failed))
        for i in failed:
            lost[i] += 1
    assert len(failures) == 280 and min(failures) == 1
    assert max(lost) == 40 and sum(n > 0 for n in lost) == 22
    assert [i for i, matching in enumerate(colors)
            if len(components(layout, matching)) > 1] == [3]
    rooted = set()
    for mat in colors:
        mate = next(x for x, y in mat if y == 51)
        rooted.update(frozenset((mate, x, y)) for x, y in mat if y != 51)
    assert len(rooted) == 1250
    # The initial isolated component consists of block 1 and the root.
    # Merging three blocks restores connectivity exactly when block 1 is opened.
    assert components(layout, colors[3]) == {
        frozenset((1, 17)), frozenset(set(range(17)) - {1})}
    frames = {indices: nine_point_counts(colors, layout, indices)
              for indices in combinations(range(17), 3) if 1 in indices}
    assert len(frames) == 120
    assert [i for i, (_, _, n) in frames.items() if not n] == [(0, 1, 2)]
    assert sum(exterior <= 14 for exterior, _, _ in frames.values()) == 99
    assert frames[1, 4, 16] == (6, 8, 164)
    print("Of 120 connected frames, 119 have winning splits; 99 have at most 14 exterior cuts.")
    print("All 280 subdivisions fail. There are 27 rooted and 17 exterior-only bad triples.")
    print("22 colors witness failures. A single color rules out at most 40 subdivisions.")


if __name__ == "__main__":
    main()
