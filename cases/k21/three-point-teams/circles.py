"""Seven triples obtained by moving one point per team around a seven-cycle."""
from itertools import combinations, permutations

TEAMS = tuple(range(7))
EDGES = tuple(combinations(TEAMS, 2))


def matchings(points):
    if not points:
        yield ()
        return
    first, *others = points
    for mate in others:
        rest = [x for x in others if x != mate]
        for filling in matchings(rest):
            yield ((first, mate),) + filling


def mask(points):
    return sum(1 << x for x in points)


def circles():
    """Reversal interchanges the two selections in the cut test."""
    for tail in permutations(TEAMS[1:]):
        if tail[0] < tail[-1]:
            order = (0,) + tail
            yield tuple(order[(order.index(i) + 1) % 7] for i in TEAMS)


def patterns():
    cycles = list(circles())
    result = []
    for fixed in TEAMS:
        for pairs in matchings([i for i in TEAMS if i != fixed]):
            pair_masks = [mask(pair) for pair in pairs]
            for active in (*combinations(range(3), 2), (0, 1, 2)):
                witnesses = set()
                for i, j in permutations(active, 2):
                    for home_bit in (0, 1 << fixed):
                        witnesses.add((pair_masks[i] | home_bit, pair_masks[j] | home_bit))
                failures = 0
                for k, cycle in enumerate(cycles):
                    for side, preimage in witnesses:
                        image = mask(cycle[v] for v in TEAMS if preimage & (1 << v))
                        if image == side:
                            failures |= 1 << k
                            break
                edges = mask(EDGES.index(pairs[j]) for j in active)
                result.append((len(active), edges, failures))
    assert len(cycles) == 360 and len(result) == 420
    assert all(f.bit_count() == (72 if t == 2 else 168) for t, e, f in result)
    return result


def cover_exists(uncovered, available, caps):
    if not uncovered:
        return True
    required = uncovered.bit_count()
    groups = [[], []]
    for kind, edges, bad in available:
        gain = (uncovered & bad).bit_count()
        if gain and caps[kind - 2]:
            groups[kind - 2].append((gain, (kind, edges, bad)))
    for group in groups:
        group.sort(reverse=True)
    best = [group[:cap] for group, cap in zip(groups, caps)]
    upper = sum(gain for group in best for gain, _ in group)
    if upper < required:
        return False
    choices = [row for group, top in zip(groups, best) if top
               for gain, row in group if upper - top[-1][0] + gain >= required]
    # Every cover contains a choice hitting the selected cycle. Taking the first
    # such choice in a cover makes the sibling branches disjoint.
    sample = []
    remaining = uncovered
    while remaining and len(sample) < 20:
        lowest = remaining & -remaining
        sample.append(lowest)
        remaining ^= lowest
    pivot = min(sample, key=lambda bit: sum(bool(bad & bit) for _, _, bad in choices))
    skipped = set()
    for row in choices:
        kind, edges, bad = row
        if not bad & pivot:
            continue
        skipped.add(row)
        next_rows = [r for r in choices if not r[1] & edges and r not in skipped]
        next_caps = list(caps)
        next_caps[kind - 2] -= 1
        if cover_exists(uncovered & ~bad, next_rows, next_caps):
            return True
    return False


def check(rows, doubles, triples):
    first_type = 3 if triples else 2
    _, edges, bad = next(row for row in rows if row[0] == first_type)
    caps = [doubles - (first_type == 2), triples - (first_type == 3)]
    candidates = [row for row in rows if not row[1] & edges]
    return not cover_exists(((1 << 360) - 1) ^ bad, candidates, caps)


if __name__ == "__main__":
    rows = patterns()
    for doubles, triples in [(2, 2), (5, 1), (8, 0)]:
        assert check(rows, doubles, triples)
        print(f"Verified with at most {doubles} double and exactly {triples} triple patterns.",
              flush=True)
