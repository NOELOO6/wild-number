"""Exact two-leaf component census. No package dependencies."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod


@cache
def raw(blocks, leaves):
    n = 3*blocks+leaves
    return 0 if n % 2 else prod(range(1, n, 2))


@cache
def connected(blocks, leaves):
    if leaves:
        # Pick the component of one particular singleton.
        return raw(blocks, leaves)-sum(
            comb(blocks, j)*comb(leaves-1, d-1)*connected(j, d)*raw(blocks-j, leaves-d)
            for j in range(blocks+1) for d in range(1, leaves+1) if (j, d) != (blocks, leaves))
    if not blocks:
        return 0
    return raw(blocks, 0)-sum(comb(blocks-1, j-1)*connected(j, 0)*raw(blocks-j, 0)
                             for j in range(1, blocks))


def all_shapes(t):
    for marks in [(7,), (1, 6), (2, 5), (4, 3), (1, 2, 4)]:
        for extra in range(4-len(marks)):
            parts = marks+(0,)*extra
            for prefix in product(range(t+1), repeat=len(parts)-1):
                sizes = prefix+(t-sum(prefix),)
                if min(sizes) < 0:
                    continue
                free = sizes[len(marks):]
                if 0 in free or tuple(sorted(free)) != free:
                    continue
                assignments = factorial(t)//prod(factorial(j) for j in sizes)
                if len(free) == 2 and free[0] == free[1]:
                    assignments //= 2
                ways = assignments*prod(connected(j, m.bit_count()) for m, j in zip(parts, sizes))
                remote = sum(m & 6 == 0 and 0 < j < t for m, j in zip(parts, sizes))
                yield remote, ways


def verify(n, expected):
    t = (n-2)//3
    total = raw(t, 3)
    # Every matching with at least four components has charge three.
    savings = sum((3-remote)*ways for remote, ways in all_shapes(t))
    mean_charge = n*(3-Fraction(savings, total))
    ppm = int(1000000*(1-mean_charge/3))
    if ppm != expected:
        raise ValueError((n, ppm, expected))
    print(f"K{n}: at least {ppm} exteriors per million")


if __name__ == "__main__":
    for order, bound in [(17, 143190), (23, 40795), (29, 32037), (35, 62882), (41, 105403),
                         (47, 146993), (53, 183015), (59, 212554), (65, 236206), (71, 255017)]:
        verify(order, bound)
