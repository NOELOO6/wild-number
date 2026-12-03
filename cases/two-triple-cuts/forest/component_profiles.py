"""Exact connected-component rates conditional on up to four prescribed triple blocks."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial, prod
from pathlib import Path
import sys

ABSORPTION = Path(__file__).resolve().parents[2] / "absorption"
sys.path.insert(0, str(ABSORPTION))
from marked_components import signatures
from check import completions, connected

# The root is group zero. A repeated group merges the two halves of a six-set
# when its subdivision is uniform. The second tuple lists required closed sets.
SETTINGS = {
    "HH": ((0, 1, 2), ((0, 1), (0, 2))),
    "J": ((0, 1, 1), ((1,),)),
    "badJ": ((0, 1, 2), ((1, 2), (0, 1))),
    "JH": ((0, 1, 1, 2), ((1,), (0, 2))),
    "JJ": ((0, 1, 1, 2, 2), ((1,), (2,))),
    "W": ((0, 1, 2, 3), ((1, 2), (1, 3))),
}


@cache
def sides(n, planted, groups, hub=None, marks=2):
    """Count connected sides by size and by which prescribed triples lie inside."""
    free = n // 3 - planted
    ends = sum(degree for degree, mask in groups)
    total = completions(ends, free)
    result = Counter()
    if not total:
        return result

    for subset in range(1 << len(groups)):
        inside = [group for i, group in enumerate(groups) if subset >> i & 1]
        degrees = tuple(degree for degree, mask in inside)
        outside = ends - sum(degrees)
        # Bit zero describes the root, which contributes no triple.
        mask = sum(mask for degree, mask in inside) >> 1
        # Forward selects the connected external component. Reverse selects
        # its short complement, which contains both blocks marked for merging.
        opposite = tuple(degree for i, (degree, _) in enumerate(groups) if not (subset >> i & 1))
        lower = marks if hub == "reverse" else 3
        for j in range(lower, n // 6 + 1):
            extra = j - mask.bit_count()
            if 0 <= extra <= free:
                if hub == "reverse":
                    ways = comb(free, extra) * completions(sum(degrees), extra)
                    ways *= connected(free - extra, opposite, True)
                else:
                    ways = (comb(free, extra) * connected(extra, degrees, True)
                            * completions(outside, free - extra))
                if hub is not None:
                    eligible = extra if hub == "reverse" else free-extra
                    ways *= Fraction(comb(eligible, marks), comb(n//3, marks))
                if ways:
                    result[j, mask] += Fraction(ways, total)
    return result


@cache
def grouped(n, groups, hub=None, marks=2):
    """Average over internal edge placements with the same matching signature."""
    planted = len(groups) - 1
    cells, matchings = signatures(planted)
    merged_cells = tuple(combinations_with_replacement(range(max(groups) + 1), 2))
    merged_index = [merged_cells.index(tuple(sorted((groups[a], groups[b])))) for a, b in cells]
    result = defaultdict(Counter)
    multiplicity = Counter()

    for counts, ends in matchings:
        parent = list(range(planted + 1))

        def component(i):
            while parent[i] != i:
                i = parent[i]
            return i

        signature = [0] * len(merged_cells)
        for (a, b), count, index in zip(cells, counts, merged_index):
            signature[index] += count
            if count:
                parent[component(a)] = component(b)

        contracted = defaultdict(lambda: [0, 0])
        for i, exposed in enumerate(ends):
            group = contracted[component(i)]
            group[0] += exposed
            group[1] += 1 << i

        symmetry = prod(factorial(v) for v in ends)
        symmetry *= prod(factorial(v) * (2**v if a == b else 1)
                         for (a, b), v in zip(cells, counts))
        copies, remainder = divmod(6**planted, symmetry)
        if remainder:
            raise ArithmeticError("nonintegral matching multiplicity")
        key = tuple(signature)
        multiplicity[key] += copies
        row = result[key]
        pieces = tuple(sorted(tuple(group) for group in contracted.values()))
        for position, rate in sides(n, planted, pieces, hub, marks).items():
            row[position] += copies * rate

    return merged_cells, {
        key: {position: rate / multiplicity[key] for position, rate in row.items()}
        for key, row in result.items()
    }


@cache
def charts(n, mode, hub=None, marks=2):
    """Return the edge totals, the individual matching rows, and the closure count."""
    groups, required = SETTINGS[mode]
    planted = len(groups) - 1
    cells, rates = grouped(n, groups, hub, marks)
    sizes = [sum(1 if i == 0 else 3 for i, a in enumerate(groups) if a == group)
             for group in range(max(groups) + 1)]
    used = [i for i, (a, b) in enumerate(cells) if a != b or sizes[a] > 1]
    edge_totals = [comb(sizes[a], 2) if a == b else sizes[a] * sizes[b]
                   for a, b in (cells[i] for i in used)]
    rows = []

    for signature, values in rates.items():
        chart = Counter()
        for (j, mask), value in values.items():
            if mode == "HH":
                a, b = mask & 1, mask >> 1
            elif mode == "JH":
                a, b = (mask & 3).bit_count(), mask >> 2
            elif mode == "W":
                a, b = (mask & 3).bit_count(), (mask & 5).bit_count()
            elif mode == "JJ":
                a, b = (mask & 3).bit_count(), (mask >> 2).bit_count()
            else:
                a, b = mask.bit_count(), 0
            chart[j, a, b, planted - mask.bit_count()] += value

        closed = []
        for region in required:
            edges = sum(v for v, (a, b) in zip(signature, cells) if a in region and b in region)
            closed.append(int(2 * edges == sum(sizes[i] for i in region)))
        rows.append(([1] + [signature[i] for i in used] + closed, chart))
    return [n] + edge_totals + [1] * len(required), rows, len(required)
