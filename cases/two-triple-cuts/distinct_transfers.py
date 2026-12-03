"""Charge a new one-triple obstruction once per distinct triple of ordinary vertices."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
import os
import subprocess
import sys
import tempfile

from cut_transfer import partitions, rooted
from destination_repairs import SHORES, THRESHOLDS, repair_deficit
from repair_distribution import pairings
from socket_transfers import source_atom, transfer_table


def rooted_triplet_price(size, distinct, bounds):
    """Sum genuine source repairs creating a particular forbidden triple over all colors and triples."""
    def count(internal, mate):
        # The support consists of T and the root. It has two opposing edges.
        return source_atom(26, size, 2, internal + mate, 1, mate, bounds)

    return ((45*distinct + 1275) * count(0, 0) +
            (3*distinct - 1275) * (count(1, 0) + count(0, 1)))


def price(tables, lo, hi, bounds=(), thresholds=THRESHOLDS):
    scale = lcm(*thresholds)
    weights = [scale//q for q in thresholds]
    deficit = sum(w*repair_deficit(a, q) for a, q, w in zip(SHORES, thresholds, weights))
    single = sum(w*rooted_triplet_price(a, hi, bounds) for a, w in zip(SHORES, weights))
    maxima = {True: 0, False: 0}
    for parts, table in tables:
        bill = sum(w*sum(table[a][2:]) for a, w in zip(SHORES, weights))
        square = parts[0] == 2
        maxima[square] = max(maxima[square], bill)
    multiple = 2550*maxima[False] + 3*(1275-lo)*max(0, maxima[True]-maxima[False])
    return (Fraction(51*deficit, pairings(52)) + Fraction(single+multiple, partitions(51))) / scale


def check_triples():
    """Compare all 84 labeled prospective triples with direct K9 swaps for a fixed color."""
    from check_conditional import components, matchings, partitions as layouts
    ordinary = [x for x in range(10) if x != 1]
    matching, _ = matchings((5,))
    counts = Counter()
    for blocks in layouts(ordinary):
        if len(components((2, *blocks), matching)) != 2:
            continue
        for x, y in combinations(ordinary, 2):
            flip = (1 << x) | (1 << y)
            after = [block ^ flip if (block & flip).bit_count() == 1 else block for block in blocks]
            if len(components((2, *after), matching)) == 1:
                counts.update(block for block in after if block not in blocks)
    for points in combinations(ordinary, 3):
        triple = sum(1 << x for x in points)
        mate = int(bool(triple & 1))  # the singleton is 1 and its partner is 0
        internal = sum((edge & triple) == edge for edge in matching)
        assert counts[triple] == source_atom(5, 1, 2, internal+mate, 1, mate)
    print("All 84 distinct K9 triples agree with direct successful exchanges.")


def check_avoidance_caps():
    """Use three classes of three ordinary vertices to test the forward-only cap at K9."""
    from check_conditional import components, matchings, partitions as layouts
    ordinary = [x for x in range(10) if x != 1]
    classes = [sum(1 << x for x in ordinary[i:i+3]) for i in range(0, 9, 3)]

    def clear(block):
        return all((block & cl).bit_count() == 1 for cl in classes)

    scale = 10**8
    bounds = [scale]
    for q in (3, 6, 9):
        maximum = max(sum(all(map(clear, blocks)) for blocks in layouts(list(region)))
                      for region in combinations(ordinary, q))
        bounds.append((maximum*scale + partitions(q)-1)//partitions(q))
    bounds = tuple(bounds)
    for parts in rooted(5):
        c, d = matchings(parts)
        count = 0
        for blocks in layouts(ordinary):
            if not all(map(clear, blocks)):
                continue
            if len(components((2, *blocks), c)) != 2 or len(components((2, *blocks), d)) != 1:
                continue
            for x, y in combinations(ordinary, 2):
                flip = 1 << x | 1 << y
                after = [b ^ flip if (b & flip).bit_count() == 1 else b for b in blocks]
                if len(components((2, *after), c)) == 1 and len(components((2, *after), d)) == 2:
                    count += 1
        assert count <= transfer_table(parts, bounds)[1][1] <= transfer_table(parts)[1][1]
    print("The capped transfer bounds cover direct K9 swaps from every rainbow layout.")


def avoidance_bounds(lo, hi):
    """Rebuild the upper envelopes for all cell sizes in the stated interval."""
    absorption = Path(__file__).resolve().parents[1] / "absorption"
    sys.path.insert(0, str(absorption))
    from small_components import SCALE, avoidance_table, distinct_interval

    bounds = [SCALE]
    with tempfile.TemporaryDirectory() as directory:
        executable = Path(directory) / "avoidance"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-fsanitize=undefined",
                        "-fno-sanitize-recover=all", str(absorption/"avoidance.cpp"), "-o", str(executable)],
                       check=True)
        for q in range(3, 52, 3):
            low = distinct_interval(51, 1, 51, 1275, lo, q)[0]
            high = distinct_interval(51, 1, 51, 1275, hi, q)[1]
            rows = avoidance_table(str(executable), 51, 1, q, incidence=True)
            bound = max(upper for lower, upper in rows[low:high+1] if lower <= upper)
            bounds.append(min(SCALE, bound))
    return tuple(bounds)


if __name__ == "__main__":
    check_triples()
    check_avoidance_caps()
    tables = [(parts, transfer_table(parts)) for parts in rooted(26)]
    assert len(tables) == 1575
    upper = price(tables, 676, 700)
    assert upper == Fraction(13171954000697586661569594458628906, 82770152540669787020023960873484375)
    assert upper < Fraction(159600, 1000000)
    print("Distinct-root transfer bound for 676 through 700:", upper)
    bounds = avoidance_bounds(676, 725)
    capped = [(parts, transfer_table(parts, bounds)) for parts in rooted(26)]
    upper = price(capped, 676, 725, bounds)
    assert upper == Fraction(2041028008736896367742978276068384639602239,
                             13875756288399592397422924409249152000000000)
    assert upper < Fraction(147600, 1000000)
    print("Root-free transfer bound for 676 through 725:", upper)
    bounds = avoidance_bounds(726, 750)
    capped = [(parts, transfer_table(parts, bounds)) for parts in rooted(26)]
    thresholds = (372, 462, 534, 588, 624, 642)
    upper = price(capped, 726, 750, bounds, thresholds)
    assert upper == Fraction(14237915786616719490871444352066929057224776739,
                             96896966948210602286713527600790941824000000000)
    assert upper < Fraction(146960, 1000000)
    print("Root-free transfer bound for 726 through 750:", upper)
