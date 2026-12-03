"""Exact incidences of marked cubic blocks whose three edges are bridges."""
from fractions import Fraction
from functools import cache
from math import comb

from repair_distribution import connected, pairings


def pendant(sizes, extra_leaves, is_root, ports):
    # Add a degree-one vertex for each labeled external port. An edge from
    # one port to another represents a direct edge between the marked blocks.
    return connected((0, ports + extra_leaves + is_root, 0, sizes))


def two_centers(remaining, leaves, root, root_at_first):
    """Pairings in which both marked cubic vertices have only bridge edges.

    The four side branches are ordered by their sockets, with the first two
    at the first center. The last piece connects the two inward sockets.
    """
    @cache
    def allocate(piece, triples, singles, has_root, required):
        if piece == 5:
            return int(triples == singles == has_root == required == 0)
        ports = 2 if piece == 4 else 1
        count = 0
        for size in range(triples + 1):
            for ordinary in range(singles + 1):
                for held in range(has_root + 1):
                    direct = int(piece < 2 and held and size == ordinary == 0)
                    if direct > required:
                        continue
                    ways = (comb(triples, size) * comb(singles, ordinary)
                            * pendant(size, ordinary, held, ports))
                    if ways:
                        count += ways * allocate(piece + 1, triples - size,
                                                 singles - ordinary, has_root - held,
                                                 required - direct)
        return count

    return 9 * allocate(0, remaining, leaves, root, root_at_first)


def bridge_prices():
    def one_port(size):
        return 3 * size * connected((0, 0, 1, size-1))

    # Fix a center. Its three ordered pendant components contain 15 blocks.
    single = sum(comb(15,a) * comb(15-a,b) * one_port(a) * one_port(b) * one_port(15-a-b)
                 for a in range(1,14,2) for b in range(1,15-a,2))
    intrinsic = Fraction(16 * single, pairings(48))
    # Condition on no loop in T, then distinguish the root partner's position.
    absent = pairings(52) - 6*pairings(50) + 3*pairings(48)
    present = 3*(pairings(50) - pairings(48))
    ordinary = Fraction(16*two_centers(15,0,1,0), absent)
    root_tip = Fraction(16*two_centers(15,0,1,1), present)
    assert intrinsic == Fraction(520492843008,15525167464235)
    assert ordinary == Fraction(134137802041344,153056980514451325)
    assert root_tip == Fraction(824355532800,127306373206727)
    return intrinsic, ordinary, root_tip


def check_by_edge_deletion():
    """Test the component product on small graphs including trivalent centers."""
    from check_six_socket import all_matchings

    for triples, leaves in [(0,3), (1,2), (0,1)]:
        # The last singleton is distinguished as the root.
        groups = [i for i in range(2 + triples) for _ in range(3)]
        groups.extend(range(2 + triples, 3 + triples + leaves))
        counts = [0, 0]
        for matching in all_matchings(list(range(len(groups)))):
            def component_count(ignore):
                parents = list(range(max(groups) + 1))

                def top(x):
                    while parents[x] != x:
                        x = parents[x]
                    return x

                for i, (a,b) in enumerate(matching):
                    if i != ignore:
                        parents[top(groups[a])] = top(groups[b])
                return len({top(x) for x in range(len(parents))})

            if component_count(-1) != 1:
                continue
            centers = [i for i,(a,b) in enumerate(matching) if min(groups[a],groups[b]) < 2]
            if all(component_count(i) == 2 for i in centers):
                hit = any(max(a,b) == len(groups)-1 and min(a,b) < 3 for a,b in matching)
                counts[hit] += 1
        assert counts == [two_centers(triples, leaves, 1, hit) for hit in (0,1)]
        assert (sum(counts) > 0) == (leaves > 1)
        print('Two marked centers, remaining triples and leaves', triples, leaves, counts)


if __name__ == '__main__':
    check_by_edge_deletion()
    print('Expected bridge incidences:', *bridge_prices())
