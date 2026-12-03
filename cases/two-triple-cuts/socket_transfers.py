"""Transfer counts restricted to exchanges that actually repair the source color."""
from functools import cache
from math import comb, prod
from itertools import product
from conditional_swaps import root_free_cap, total, tipped
from cut_transfer import partitions, first_supports

@cache
def connected_shape(shape, crossings):
    """Connected pairings with specified crossings between two lists of block degrees.

    Each consecutive four entries count blocks of degrees zero through three in one cell.
    """
    cells = [sum((k * shape[s + k] for k in range(4))) for s in (0, 4)]
    raw = total(*cells, crossings)
    if not raw or not any(shape):
        return 0
    if sum(shape) == 1:
        return raw
    if shape[0] or shape[4]:
        return 0
    # Subtract disconnected cases by the component containing a fixed first block.
    first = next((i for i, c in enumerate(shape) if c))
    limits = tuple((c - (i == first) for i, c in enumerate(shape)))
    result = raw
    for pick in product(*(range(n + 1) for n in limits)):
        tail = tuple((n - k for n, k in zip(limits, pick)))
        if not any(tail):
            continue
        selected = tuple((k + (i == first) for i, k in enumerate(pick)))
        mult = prod((comb(n, k) for n, k in zip(limits, pick)))
        left = [sum((k * selected[s + k] for k in range(4))) for s in (0, 4)]
        for h in range(min(*left, crossings) + 1):
            other = total(cells[0] - left[0], cells[1] - left[1], crossings - h)
            if other:
                result -= mult * connected_shape(selected, h) * other
    assert 0 <= result <= raw
    return result

@cache
def still_connected(u, v, mark, cross, one, two, bounds=()):
    """Triple refinements keeping a matching connected after one specified edge is removed."""
    if min(u, v) < 0 or u % 3 or v % 3:
        return 0
    sizes = (u, v)
    if mark >= 0 and (not sizes[mark]):
        return 0
    # Contract the ordinary partner of the singleton, if it lies in this shore.
    shape = [0] * 8
    for cell, n in enumerate(sizes):
        shape[4 * cell + 3] = n // 3 - int(mark == cell)
        shape[4 * cell + 2] = int(mark == cell)
    sockets = [n - int(mark == i) for i, n in enumerate(sizes)]
    h = cross - int(one != two)
    ys = sockets.copy()
    ys[one] -= 1
    ys[two] -= 1
    if min(ys) < 0:
        return 0
    remaining = total(*ys, h)
    endpoint_choices = sockets[one] * (sockets[two] - int(two == one))
    if not remaining or not endpoint_choices:
        return 0
    count = 0
    # Expose the ordered endpoints. The second socket can be in the first block.
    for k in (1, 2, 3):
        start = 4 * one + k
        ways = shape[start] * k
        if not ways:
            continue
        after = shape.copy()
        after[start] -= 1
        after[start - 1] += 1
        for l in (1, 2, 3):
            end = 4 * two + l
            n = ways * after[end] * l
            if n:
                cooked = after.copy()
                cooked[end] -= 1
                cooked[end - 1] += 1
                count += n * connected_shape(tuple(cooked), h)
    num = partitions(u) * partitions(v) * count
    den = endpoint_choices * remaining
    q, r = divmod(num, den)
    assert r == 0
    return root_free_cap(q, u, v, bounds)

@cache
def nonbridge_tipped(u, v, mark, inside, cross, outside, side, bounds=()):
    step = -1 if side == 0 else 1
    x, y = (u + step, v - step)
    if min(x, y) < 0 or x % 3 or y % 3:
        return 0
    same = 2 * (inside if side == 0 else outside)
    # Moving an endpoint of an internal edge makes it cross cells and conversely.
    # A switched singleton partner lies on a bridge and contributes zero here.
    out = same * still_connected(x, y, mark, cross + 1, 1 - side, side, bounds)
    if cross:
        out += cross * still_connected(x, y, mark, cross - 1, 1 - side, 1 - side, bounds)
    return out

@cache
def source_atom(p, j, t, h, beta, mate, bounds=()):
    """Contribution of one opposing support signature, counting only genuine source repairs."""
    n = 2 * p - 1
    a = 3 * j
    b = 2 * t - beta
    alpha = j % 2
    k = (a - alpha) // 2
    root = beta + mate
    inside = h - (root == 2)
    cross = 2 * (t - h) - (root == 1)
    outside = p - 2 * t + h - (root == 0)
    lm = 1 - mate if alpha else -1
    rm = 1 - mate if not alpha else -1
    result = 0
    for x in range(min(k, inside) + 1):
        for y in range(max(0, k - x - outside), min(k - x, cross) + 1):
            z = k - x - y
            i = 2 * x + y + alpha * mate
            if i % 3 == 0:
                continue
            g = 0 if i % 3 == 1 else 1
            arg1 = (i, a - i, lm, x, y, z, g, bounds)
            arg2 = (b - i, n - a - b + i, rm, inside - x, cross - y, outside - z, 1 - g, bounds)
            l = tipped(*arg1)
            r = tipped(*arg2)
            if not l or not r:
                continue
            ln = nonbridge_tipped(*arg1)
            rn = nonbridge_tipped(*arg2)
            assert 0 <= ln <= l and 0 <= rn <= r
            # The exchange fails to repair exactly when both edges are bridges.
            result += comb(inside, x) * comb(cross, y) * comb(outside, z) * (l * r - (l - ln) * (r - rn))
    return result

def directed_table(parts, bounds=()):
    p = sum(parts)
    n = 2 * p - 1
    largest = n // 6
    raw = [[0] * (largest + 1) for _ in range(largest + 1)]
    for (t, h, beta, mate), mult in first_supports(parts).items():
        b = 2 * t - beta
        if b % 3 or not 0 < b <= n // 2:
            continue
        for j in range(1, largest + 1):
            raw[j][b // 3] += mult * source_atom(p, j, t, h, beta, mate, bounds)
    return raw


def transfer_table(parts, bounds=()):
    # The initial layout avoids all rooted triples. After an exchange it may contain one.
    reverse = directed_table(parts)
    forward = directed_table(parts, bounds) if bounds else reverse
    sizes = range(len(reverse))
    return [[min(forward[j][s], reverse[s][j]) for s in sizes] for j in sizes]

def replay():
    from destination_repairs import MARGIN, price
    from cut_transfer import rooted
    tables = [(parts, transfer_table(parts)) for parts in rooted(26)]
    assert len(tables) == 1575
    for first_long, kept in [(3, 10), (4, 123), (5, 246)]:
        failure, _ = price(tables, kept, first_long)
        assert failure < MARGIN
        print(f'Cut sizes from {first_long} triples: {kept + 1} repairs, exceptional mass {failure}')
if __name__ == '__main__':
    replay()
