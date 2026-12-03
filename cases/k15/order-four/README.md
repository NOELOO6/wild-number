# Deletions under symmetries of order four and eight

**Every prescribed vertex deletion from a K16 coloring with a color-permuting symmetry of order four or eight has wild number ten.** Together with the odd-order result, this forces the vertex-symmetry group of any counterexample completion to be an elementary abelian 2-group, including the possibility of the trivial group. Indeed Cauchy's theorem first implies that the group has two-power order. An element of order greater than two would have a power of order four. In a group where every element is its own inverse, reversing the factors of a product shows that all elements commute. This restricts the symmetry of a possible counterexample; the unrestricted K15 case remains open. [All search verdicts and independent counts](https://github.com/NOELOO6/wild-number/actions/runs/47054466013) · [Odd-order result](../order-three/)

| Vertex cycles | Deletion positions tested | Orbit covers per position | Labeled palettes per position |
| --- | ---: | ---: | ---: |
| 4+4+4+1+1+1+1 | 2 | 25,526,016 | 118,487,384,064 |
| 4+4+4+2+1+1 | 3 | 46,199,488 | 53,597,011,968 |
| 4+4+4+2+2 | 2 | 21,717,504 | 9,965,666,304 |
| 4+4+4+4 | 1 | 140,671,646,288 | 3,051,797,250,048 |
| 8+8 | 1 | 56,616 | 1,709,056 |

All seven shards for four four-cycles and every position in the other four cases passed. Each weighted total agrees with the independent dynamic program. All palettes found a witness among the sampled partitions. The terminal fourfold verification is an exhaustive C++ computation.

Let $g$ be a color-permuting symmetry of order four in a minimum proper coloring of K16. Its square is an involution. If there are $q$ four-cycles, this square fixes exactly $16-4q$ vertices. A nonidentity symmetry fixes at most half the vertices, and eight fixed vertices give an invariant split into halves, for which every deletion is solved. It remains to check three four-cycles with a residual permutation of four points, or four four-cycles. The three residual cases have cycle lengths 1+1+1+1, 2+1+1 and 2+2. For order eight, one eight-cycle also gives the solved eight-fixed case on taking the fourth power. Two eight-cycles give a small independent search. [Fixed-set theorem](../../one-extra/FixedVertexBound.lean) · [Invariant halves](../Teams.lean)

## Cyclic matching orbits

The checker generates every one of the 2,027,025 perfect matchings by assigning a partner to the least unused vertex. It keeps the least matching of each cyclic orbit whose distinct members are edge-disjoint. The union of the matchings in such an orbit is a union of complete vertex-edge orbits. Two color orbits coexist precisely when their sets of vertex-edge orbits are disjoint. A partition of every edge orbit therefore specifies a compatible cover. For each cover, all actual choices of matchings with the prescribed edge-orbit sets are retained.

A deletion can be normalized to one position for each distinct vertex-cycle length: rotations within a cycle and swaps of equal-length cycles commute with the specified permutation. After marking a vertex, the checker fixes an edge orbit and enumerates the commuting permutations preserving both the mark and that orbit. These relabelings give equivalent choices for the color orbit that covers the designated edge. The checker verifies that their images account for every such initial choice.

A bank of 512 five-triple partitions keeps the prescribed vertex as a singleton. For a matching, it tests all cut sets consisting of two or three of its edges against the unions of two blocks in every candidate partition, and does this for the entire cyclic orbit. The search keeps the partitions common to every choice left in a branch. If the common set becomes empty it refines to individual matchings. As a last resort it checks every partition of the specific coloring. An independent dynamic program counts all orbit covers and all labeled palettes without the initial symmetry reduction. Run `cyclic SHAPE count` for this count and `cyclic SHAPE ROOT` for verification. A shape is the list of vertex-cycle lengths in order. [Exhaustive checker](cyclic.cpp)


## Independent eight-cycle Lean certificate

Lean enumerates all perfect matchings by choosing the partner of the smallest unused point, tests overlap against every rotation, and retains each orbit once. It verifies that 14,317 matching orbits yield 750 distinct sets of edge orbits. It then checks all 56,616 covers and all 1,709,056 actual palettes against valid partitions generated inside Lean, without reducing by the centralizer. Every palette has a winning partition. The two equal vertex cycles can be exchanged when normalizing a prescribed deletion. Replay with `bash verification/replay.sh order-eight`. [Lean certificate](EightOrbits.lean) · [Successful clean run](https://github.com/NOELOO6/wild-number/actions/runs/47054928048)

## Klein four-group actions

After the cyclic exclusions, any two distinct nonidentity symmetries of a counterexample commute and generate a Klein four-group. Its action has common fixed points, two-point orbits with one of the three stabilizers of order two, and regular four-point orbits. Write $f$ for the common fixed points, $a,b,c$ for the numbers of two-point orbits of the three types, and $v$ for the number of regular orbits. The vertex count is $f+2(a+b+c)+4v=16$. Each involution fixes $f+2a$, $f+2b$, or $f+2c$ points. The six- and eight-fixed cases have been solved, so these three counts belong to $\{0,2,4\}$. After ordering $a,b,c$, exactly nine types remain. Their input names are V followed by the five counts in order. Lean verifies this list and the elementary abelian conclusion from the order obstruction. [Group theorems](TwoGroupObstruction.lean)

The checker applies all four group elements when testing a matching orbit. A choice of chosen vertex is needed for each distinct stabilizer of a vertex. The initial normalization uses equivariant permutations: a base vertex of a transitive orbit can be sent to any vertex with exactly the same stabilizer, and the images of the other points follow by applying the group. The three two-point stabilizers remain distinguished during the search.
