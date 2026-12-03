# Repartitioning any nine points without a rooted obstruction

Fix a proper edge coloring by perfect matchings, a root, and nine other points
forming a set S. Call a triple forbidden when its union with the root is closed
under some color matching. **At least 16 of the 280 partitions of S into three
triples avoid every forbidden triple.** If every color whose root mate lies in S
has an edge from S together with the root to its complement, **at least 36
partitions avoid every forbidden triple**. The second hypothesis holds whenever
contracting S to one block, keeping the root singleton and keeping some blocks
outside S yields a connected graph for every color, provided there are points
outside S.

These bounds apply simultaneously to all colors and to every choice of S.
They address precisely the rooted one-triple components. Larger components
can still disconnect a color after a re-split. In a coarsely connected frame,
each specified additional triple spoils at most ten partitions. Even after
prohibiting any three additional triples, at least six choices remain. Thus
an obstruction to every completion must involve at least four distinct
exterior-supported forbidden triples beyond the rooted triples.

## Incidences on nine points

Write b for the number of distinct forbidden triples. Each forbidden triple
contains a root mate u and one matching edge on the remaining two points.
For each u there are at most four such edges on the other eight points, giving
b ≤ 36. If the stated edge-to-the-complement condition holds, the bound drops
to three edges per root mate, so b ≤ 27. There are at most 24 forbidden triples
on an eight-set, since each of its eight root mates has at most three edges
on the other seven points.

Write d(v) for the number of forbidden triples containing v, and q(v,w) for
the number containing a given pair. Then

- max(0,b−24) ≤ d(v) ≤ 12. At most four triples come from the color with
  root mate v. Each of the other eight possible mates contributes at most one
  triple through v. Under the edge-to-the-complement hypothesis, d(v) ≤ 11.
- The sum of the nine d(v) is 3b, and the sum of the eight q(v,w) at v is
  2d(v).

Let D count **ordered** pairs of disjoint forbidden triples. For two distinct
triples with intersection size t, their disjointness indicator equals
1−t+binom(t,2). For identical triples the same expression is one, so summing
over all ordered pairs and subtracting the diagonal gives

    D = b² − b − Σ_v d(v)² + Σ_{v<w} q(v,w)².

Cauchy–Schwarz at each vertex gives Σ_{w≠v} q(v,w)² ≥ (2d(v))²/8.
Each unordered pair occurs twice, yielding

    4D ≥ 4b² − 4b − 3Σ_v d(v)².

Each forbidden triple occurs in ten of the 280 partitions. An ordered pair of
disjoint triples determines exactly one partition. For i=0,1,2,3 forbidden
blocks in a partition one has 3 + i(i−1) ≤ 3i + 3·1[i=0]. Thus the number G of
fully clean partitions satisfies

    3G ≥ 840 − 30b + D.

## Exact integer bound

Take L=max(0,b−24), and U=12 or 11 according to the hypothesis. With
e=3b−9L and m=U−L, the sum of squared degrees is at most

    9L² + 2Le + floor(e/m) m² + (e mod m)².

When m=0, all degrees equal L and the last two terms vanish. This formula
follows by moving units from a smaller positive offset to a larger unsaturated
one until at most one offset lies strictly between zero and m. Substitution
in the two incidence inequalities proves the stated lower bounds. In the
stronger case, b≤24 gives at least 40 completions directly. At b=25, 26 and
27 the bounds are 36, 38 and 38. In the unrestricted case the minimum 16
in the certificate occurs at b=36.

[NineRootSplits.lean](NineRootSplits.lean) proves the numerical implication
from the two incidence inequalities and degree data, including the integer
box bound, and verifies the eight-term pair-degree inequality and individual overlap and partition scores.
[check_nine_root_splits.py](check_nine_root_splits.py) independently
enumerates the nine-point incidence geometry, verifies the square ceilings
by dynamic programming, and cross-checks direct colorings, pair counts and
completed partitions. Run it with Python 3 from any directory.
