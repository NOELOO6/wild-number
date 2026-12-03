"""Directed exchange counts indexed by old/new intersection and both root mates."""
from collections import Counter
from functools import cache
from itertools import product
from math import comb

from conditional_swaps import tipped
from cut_transfer import cycles
from socket_transfers import nonbridge_tipped


@cache
def root_strings(length):
    tally = Counter()
    for first, second in product(range(2), repeat=2):
        states = {(first + second, first * second, second): 1}
        for _ in range(2, length):
            nxt = Counter()
            for (total, edges, prev), count in states.items():
                for bit in (0, 1):
                    nxt[total + bit, edges + prev * bit, bit] += count
            states = nxt
        for (total, edges, last), count in states.items():
            tally[total, edges + last * first, first, second, last] += count
    return tally


@cache
def free_strings(parts):
    if not parts:
        return {(0, 0): 1}
    first = Counter()
    for (s, h, _, _), n in cycles(parts[0]).items():
        first[s, h] += n
    result = Counter()
    for (s, h), n in first.items():
        for (t, k), m in free_strings(parts[1:]).items():
            result[s + t, h + k] += n * m
    return result


def supports(parts):
    tally = Counter()
    for (s, h, first, second, last), count in root_strings(parts[0]).items():
        for (t, k), m in free_strings(parts[1:]).items():
            tally[s + t, h + k, first, second, last] += count * m
    return tally


@cache
def joint_atom(p, j, t, h, beta, mate, last, bounds=()):
    n = 2 * p - 1
    a, b, alpha = 3*j, 2*t-beta, j % 2
    k = (a - alpha)//2
    # Remove c's root edge. The separate c edge through d(root) joins
    # the d-edge carrying 'beta' to its other cyclic neighbor 'last'.
    inside = h - (beta + mate == 2)
    cross = 2*(t-h) - (beta + mate == 1)
    outside = p - 2*t + h - (beta + mate == 0)
    special = beta + last
    counts = (outside, cross, inside)
    assert counts[special] > 0
    lm = 1-mate if alpha else -1
    rm = 1-mate if not alpha else -1
    tally = Counter()
    for x in range(min(k,inside)+1):
        for y in range(max(0,k-x-outside), min(k-x,cross)+1):
            z = k-x-y
            i = 2*x+y+alpha*mate
            if i % 3 == 0:
                continue
            g = 0 if i%3 == 1 else 1
            arg1 = i, a-i, lm, x, y, z, g, bounds
            arg2 = b-i, n-a-b+i, rm, inside-x, cross-y, outside-z, 1-g, bounds
            left, right = tipped(*arg1), tipped(*arg2)
            if not left or not right:
                continue
            lnb, rnb = nonbridge_tipped(*arg1), nonbridge_tipped(*arg2)
            good = left*right - (left-lnb)*(right-rnb)
            draw = (z,y,x)
            weight = comb(inside,x)*comb(cross,y)*comb(outside,z)
            contains, rem = divmod(weight*draw[special], counts[special])
            assert rem == 0
            tally[i,mate,0] += (weight-contains)*good
            tally[i,mate,1] += contains*good
    return tuple((key,value) for key,value in tally.items() if value)


def joint_directed(parts, bounds=()):
    p = sum(parts)
    largest = (2*p-1)//6
    table = [[Counter() for _ in range(largest+1)] for _ in range(largest+1)]
    for (t,h,beta,mate,last), mult in supports(parts).items():
        b = 2*t-beta
        if b%3 or not 0 < b//3 <= largest:
            continue
        for j in range(1,largest+1):
            dest = table[j][b//3]
            for key, num in joint_atom(p,j,t,h,beta,mate,last,bounds):
                dest[key] += mult*num
    return table


def joint_table(parts, bounds=()):
    directions = joint_directed(parts, bounds)
    result = [[0 for row in directions] for row in directions]
    for j, row in enumerate(directions):
        for s, counts in enumerate(row):
            result[j][s] = sum(min(n, directions[s][j][i,gamma,eta])
                               for (i,eta,gamma), n in counts.items())
    return result
