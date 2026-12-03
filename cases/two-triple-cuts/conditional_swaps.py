"""Count old cuts and newly aligned cuts conditional on two connected shores."""
from functools import cache
from math import comb, factorial
from fractions import Fraction
from repair_distribution import bridge_counts, pairings
from cut_transfer import first_supports, partitions, rooted

@cache
def total(s0, s1, cross):
    """Labelled pairings of two socket classes having exactly cross mixed edges."""
    if cross < 0 or cross > min(s0, s1):
        return 0
    return comb(s0, cross) * comb(s1, cross) * factorial(cross) * pairings(s0 - cross) * pairings(s1 - cross)

@cache
def connected(u, v, mark, cross):
    """Counts connected pairings. mark is the cell of the degree-two block, or -1."""
    if mark == 1:
        return connected(v, u, 0, cross)
    if u == 0:
        return connected(v, 0, -1, cross) if v else 0
    s0 = 3 * u - int(mark == 0)
    s1 = 3 * v
    pop = total(s0, s1, cross)
    if not pop:
        return 0
    # Classify the component containing the first (marked, if any) block in cell zero.
    count = pop
    for i in range(1, u + 1):
        for j in range(v + 1):
            if (i, j) == (u, v):
                continue
            mult = comb(u - 1, i - 1) * comb(v, j)
            x = 3 * i - int(mark == 0)
            y = 3 * j
            for z in range(min(x, y, cross) + 1):
                tail = total(s0 - x, s1 - y, cross - z)
                if tail:
                    count -= mult * connected(i, j, mark, z) * tail
    assert 0 <= count <= pop
    return count

def root_free_cap(count, u, v, bounds):
    """Upper count from independent triple partitions of the two specified cells.

    bounds[q//3] is an upper avoidance probability in units of 10^-8.
    The empty tuple leaves the exact connected-refinement count unchanged.
    """
    if not bounds or not count:
        return count
    maximum = partitions(u)*partitions(v)*bounds[u//3]*bounds[v//3] // (10**8)**2
    return min(count, maximum)


@cache
def refinements(u, v, mark, cross, bounds=()):
    """Partitions of the two ordinary cells making the chosen matching connected."""
    if u % 3 or v % 3:
        return 0
    if mark == 0 and (not u) or (mark == 1 and (not v)):
        return 0
    pop = total(u - int(mark == 0), v - int(mark == 1), cross)
    if not pop:
        return 0
    good = connected(u // 3, v // 3, mark, cross)
    val, rem = divmod(partitions(u) * partitions(v) * good, pop)
    assert rem == 0
    return root_free_cap(val, u, v, bounds)

@cache
def tipped(u, v, mark, inner, cross, outer, side, bounds=()):
    """Choose a vertex to change cell and count refinements keeping this shore connected."""
    du = -1 if side == 0 else 1
    uu, vv = (u + du, v - du)
    if uu < 0 or vv < 0 or uu % 3 or vv % 3:
        return 0
    # The chosen vertex belongs to an internal edge, a crossing edge, or the root edge.
    same = 2 * (inner if side == 0 else outer)
    val = same * refinements(uu, vv, mark, cross + 1, bounds)
    if cross:
        val += cross * refinements(uu, vv, mark, cross - 1, bounds)
    if side == mark:
        val += refinements(uu, vv, 1 - mark, cross, bounds)
    return val

@cache
def support_costs(p, j, t, h, beta, mate):
    """Conditional old and new costs per support with this alternating-cycle signature."""
    n = 2*p - 1
    a = 3*j
    b = 2*t - beta
    alpha = j % 2
    k = (a - alpha) // 2
    old_total = 0
    new_total = 0
    root_type = beta + mate
    inside = h - (root_type == 2)
    cross = 2 * (t - h) - (root_type == 1)
    outside = p - 2 * t + h - (root_type == 0)
    lmark = 1 - mate if alpha else -1
    rmark = 1 - mate if not alpha else -1
    for x in range(min(k, inside) + 1):
        for y in range(max(0, k - x - outside), min(k - x, cross) + 1):
            z = k - x - y
            i = 2 * x + y + alpha * mate
            w = comb(inside, x) * comb(cross, y) * comb(outside, z)
            if i % 3 == 0:
                old_total += w * refinements(i, a - i, lmark, y) * refinements(b - i, n - a - b + i, rmark, cross - y)
                continue
            # One ordinary point switches cells on each shore in opposite directions.
            g = 0 if i % 3 == 1 else 1
            left = tipped(i, a - i, lmark, x, y, z, g)
            right = tipped(b - i, n - a - b + i, rmark, inside - x, cross - y, outside - z, 1 - g)
            new_total += w * left * right
    return old_total, new_total


def cut_transitions(parts, j, supports=None):
    """Count old cuts and new cuts, the latter by the number of triples on the smaller shore."""
    p = sum(parts)
    n = 2*p - 1
    old_total = 0
    new_cuts = [0] * (n // 6 + 1)
    if supports is None:
        supports = first_supports(parts)
    for (t, h, beta, mate), mult in supports.items():
        b = 2*t - beta
        if b % 3 or not 0 < b <= n // 2:
            continue
        old, count = support_costs(p, j, t, h, beta, mate)
        old_total += mult * old
        new_cuts[b // 3] += mult * count
    return old_total, new_cuts


def costs(parts, j):
    """Count old opposing cuts and new opposing cuts over all eligible starting layouts."""
    old, new = cut_transitions(parts, j)
    return old, sum(new)


def verify(n, smaller):
    triples = n // 3
    a = smaller if smaller % 2 else triples - smaller
    b = triples - a
    layouts = partitions(n)
    matching_pop = pairings(n + 1)
    shore_count = gain = 0
    for i, x in bridge_counts((0, 1, 0, a)).items():
        for j, y in bridge_counts((0, 0, 0, b)).items():
            weight = comb(triples, a) * x * y
            shore_count += weight
            gain += weight * (9 * a * b - (2 * i - 1) * 2 * j)
    eligible, rem = divmod(shore_count * layouts, matching_pop)
    assert rem == 0 and eligible > 0
    total_gain, rem = divmod(gain * layouts, matching_pop)
    assert rem == 0
    profiles = sorted({costs(parts, smaller) for parts in rooted((n + 1) // 2)})
    capacity = 9 * a * b
    worst_loss = max((new for _, new in profiles))
    free = Fraction(total_gain - (n - 1) * worst_loss, eligible)
    print(f'K{n}, smaller shore {smaller}, eligible {eligible}, repair total {total_gain}')
    print(f'Maximum new-cut charge {worst_loss}; conditional clean repair mean at least {free} ({float(free):.5f})')
    # Charge high-failure layouts at their maximum number of exchanges.
    for limit in range(1, 7):

        def budget(k):
            cost = max(((limit + 1) * new + (capacity - k) * old for old, new in profiles))
            return (limit + 1) * total_gain > (limit + 1) * k * eligible + (n - 1) * cost
        if not budget(0):
            continue
        k = 0
        while k + 1 < capacity and budget(k + 1):
            k += 1
        bill = max(((limit + 1) * new + (capacity - k) * old for old, new in profiles))
        print(f'At most {limit} other failed colors: {k + 1} clean repairs, joint charge {bill}')
    # Charge any initial failure among the specified colors at its full cost.
    for specified in (5, 10, 11):

        def witness(k):
            excluded = max((new + (capacity - k) * old for old, new in profiles))
            return total_gain > k * eligible + specified * excluded + (n - 1 - specified) * worst_loss
        if not witness(0):
            continue
        k = 0
        while k + 1 < capacity and witness(k + 1):
            k += 1
        print(f'Any {specified} specified colors initially connected: {k + 1} clean repairs')
    return free
if __name__ == '__main__':
    for n, j in [(27, 4), (33, 5), (39, 6), (45, 7), (51, 8)]:
        assert verify(n, j) > 0
