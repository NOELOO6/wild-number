# Primitive partner groups at all odd orders

For every minimum odd coloring whose partners generate a **primitive permutation group** on the vertices, the conjecture holds unless that group is the full alternating or symmetric group. A primitive group is transitive and preserves no nontrivial partition. At degrees 15, 19, 21, 23, 25, 29, 31, 37 and 43 this gives a necessary condition on **every** counterexample, since the degrees are prime or every invariant partition has already been treated. The necessary groups there are S₁₅, S₁₉, A₂₁, S₂₃, A₂₅, A₂₉, S₃₁, A₃₇ and S₄₃ respectively. The sign follows because each partner has (n−1)/2 transpositions. [K15 partitions](../../k15/five-teams.md) · [K21 partitions](../../k21/three-point-teams/) · [K25 partitions](../../k25/five-teams/)

The unrestricted theorems leave fourteen odd degrees to examine. In the GAP Primitive Groups Library, enumerate the primitive groups of each degree up to permutation isomorphism, setting aside the two groups containing the alternating group. An elementary abelian socle acts regularly because it is abelian, normal and transitive. The regular normal subgroup theorem therefore settles every affine row. For any other group G, enumerate its classes of involutions having exactly one fixed point. All partners must belong to these classes. If their combined normal closure is proper in G, they cannot generate G. [Regular group argument](../solvable.md) · [GAP PrimGrp library](https://gap-packages.github.io/primgrp/) · [Catalogue guarantees and background](https://gap-packages.github.io/primgrp/doc/chap1.html)

| Degree | All primitive groups | Affine | No eligible involutions | Eligible classes generate a proper subgroup | Remaining proper nonaffine groups |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 15 | 6 | 0 | 4 | 0 | 0 |
| 19 | 8 | 6 | 0 | 0 | 0 |
| 21 | 9 | 0 | 7 | 0 | 0 |
| 23 | 7 | 4 | 1 | 0 | 0 |
| 25 | 28 | 22 | 0 | 4 | 0 |
| 27 | 15 | 11 | 2 | 0 | 0 |
| 29 | 8 | 6 | 0 | 0 | 0 |
| 31 | 12 | 8 | 2 | 0 | 0 |
| 33 | 4 | 0 | 0 | 1 | 1 |
| 37 | 11 | 9 | 0 | 0 | 0 |
| 39 | 2 | 0 | 0 | 0 | 0 |
| 43 | 10 | 8 | 0 | 0 | 0 |
| 45 | 9 | 0 | 7 | 0 | 0 |
| 51 | 2 | 0 | 0 | 0 | 0 |

The remaining entry is PrimitiveGroup(33,1), PSL(2,32) on its projective line. The 496-layout incidence argument proves the wild-number conjecture for every palette within that action. This settles every primitive case claimed here. [K33 construction and Lean replay](../../k33/projective/)

From this directory run `gap -q -b check.g`. The table was produced with GAP 4.16.1 and PrimGrp 4.0.3. The reduction uses the external primitive-group classification. Lean verifies the finite projective incidence calculation separately. [GAP catalogue replay](check.g)
