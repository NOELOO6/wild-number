# Partner groups of even completions

An unrestricted counterexample at K15 would generate **S15** on its vertices and **A16** after adjoining the missing vertex. In particular the K16 conclusion holds for every prescribed singleton whenever its partner group is proper in A16. At K22, K26, K34, K38 and K46 a counterexample must generate the full symmetric group. [Odd group reduction](../primitive/) · [K16 affine construction](../../k16/affine/) · [K16 invariant pairs](../../k16/eight-pairs/)

The partners of an even minimum coloring are fixed-point-free involutions, one for each color. They generate a transitive group because the partners of any given vertex visit all other vertices. If they preserve a nontrivial partition into `b` teams of size `s`, both numbers are even. An internal edge needs a color fixing its team, which then matches that whole team in pairs. Each team is fixed by exactly `s−1` colors by counting its internal edges. If `b` were odd, every one of the `bs−1` quotient involutions would fix a team, exceeding the `b(s−1)` available incidences. Thus every coloring of order congruent to two modulo four has a primitive partner group.

At order 16 the possible nontrivial team sizes are 2, 4 and 8. Each construction works with an arbitrary prescribed singleton. The same is true on the affine space of sixteen vertices. Each partner is a product of eight transpositions, so the group lies in A16. [Pairs](../../k16/eight-pairs/) · [Quartets](../../k16/four-teams/) · [Halves](../../k16/invariant-halves/) · [Affine palettes](../../k16/affine/)

## The primitive groups

The even orders still requiring work are 16, 20, 22, 26, 28, 32, 34, 38, 40, 44, 46 and 52. Enumerate each primitive group of these degrees up to permutation isomorphism. Set aside alternating, symmetric and affine groups. At a multiple of four all partners are even. Every remaining candidate needs at least `n−1` fixed-point-free involutions, and their conjugacy classes must normally generate the group. Ten catalogue actions survive these tests. [GAP Primitive Groups Library](https://gap-packages.github.io/primgrp/) · [Catalogue replay](check.g)

| Orders | Remaining actions | Obstruction |
| --- | --- | --- |
| 20, 26, 28, 32, 38, 44 | Natural projective-line actions over fields of size 19, 25, 27, 31, 37, 43 | The finite-field theorem excludes all projective palettes. |
| 22 | Mathieu group M22:2 | A single class of 1,386 involutions has no complete palette. |
| 40 | PSp(4,3), PSp(4,3):2, PSL(4,3) | A ternary edge weighting excludes a complete palette in each action. |

For Mathieu, conjugate a chosen color to one fixed representative. Every neighbor of vertex zero still needs a color compatible with the choices made. Branch on the unrepresented neighbor with the fewest available involutions, discarding every involution sharing an edge with the one chosen. All branches exhaust a required domain. At degree 40 the three actions supply 270, 306 and 2,106 fixed-point-free involutions respectively. Each matching has edge-weight sum zero modulo three, while all 780 edges together have sum one. A one-factorization would add the former sums to the latter. [Projective-line theorem](../projective-line/) · [Edge weights](edge-weights.txt)

Consequently any **primitive** counterexample at the listed even orders must generate the full alternating group when the order is divisible by four, or the symmetric group when it is two modulo four, with one additional possibility of an affine group at degree 32. The only affine degrees on the list are 16 and 32 since the degree of an affine primitive action is a prime power.

The Lean target verifies the odd-field theorem and the four exceptional finite calculations. The standalone Python replay independently expands the conjugacy classes and checks the matching obstruction. For the classification step, run `gap -q -b check.g` in this directory with PrimGrp installed. It also matches the six natural actions to their catalogue indices and verifies the generators and representatives in the exceptional data. From the repository root run `./verification/graph-bounds.sh even-partner-groups`. [Lean checker](EvenClasses.lean) · [Python replay](verify.py)
