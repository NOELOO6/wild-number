"""Excluded endpoint blocks for a reserved pair at K35."""
from fractions import Fraction as F
from math import comb, prod
from pathlib import Path
import os
import subprocess

from singleton_cuts import partitions


def covered_singles(n):
    u, t = n-2, (n-2)//3
    generic = n-3
    marks = generic+2*((u-1)//2)

    def next_block(q):
        return min(F(1), F(5, q-2), F(marks, comb(q, 3)))

    covers = []
    for j in range(2, t-2):
        a = j % 2
        weight = F(0)
        for colors, k, root in ((generic, (u-3)//2, a), (2, (u-1)//2, 0)):
            if colors == 2 and a:
                continue
            b = (3*j-root)//2
            if b > k:
                continue
            p2, p3 = F(comb(b, 2), comb(k, 2)), F(comb(b, 3), comb(k, 3))
            incidence = min(F(1), F(3+3*root, colors))
            first = min(F(1), marks*(p3+incidence*(p2-p3))/comb(3*j, 3))
            mass = F(colors*comb(k, b)*partitions(j)*partitions(t-j), partitions(t))
            weight += mass*first
        covers.append((u-3*j, weight*prod(next_block(3*h) for h in range(2, j))))
    return covers, prod(next_block(q) for q in range(u, 2, -3))


# The four cells are the intersection, first only, second only, and exterior,
# after the root and the reserved pair have been removed.
pair_cell_sizes = ((0, 3, 6, 24), (0, 6, 6, 21), (3, 3, 3, 24), (6, 0, 0, 27))


def census(temp):
    executable = Path(temp)/"source-pairs"
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O2", "-Wall", "-Wextra",
                    "-fsanitize=undefined", "-fno-sanitize-recover=all",
                    str(Path(__file__).with_name("source_pairs.cpp")), "-o", str(executable)],
                   check=True)
    rows = [tuple(map(int, line.split()))[1:] for line in
            subprocess.check_output([executable], text=True).splitlines()]
    assert len(rows) == 231 and all(len(row) == 4 for row in rows)
    return rows


def interference(n, rows, env):
    t = (n-2)//3
    factors = [F(prod(partitions(q//3) for q in cells), comb(n, 2)*partitions(t))
               * prod(env[q].top for q in cells if q)/(2 if i in (1, 2) else 1)
               for i, cells in enumerate(pair_cell_sizes)]
    return n*(n-1)*max(sum(x*c for x, c in zip(row, factors)) for row in rows)
