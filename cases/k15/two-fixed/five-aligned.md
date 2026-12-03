# Four or five aligned pairs of spokes

Let a color-permuting involution of a K16 one-factorization fix two vertices and exchange the other vertices in seven rings. Call a ring aligned if the color pair meeting it at the first fixed vertex also meets it at the second. **If at least four rings are aligned, every prescribed deletion gives wild number ten, for every compatible coloring.** For five aligned rings the fixed-axis result follows by counting relabelings. An exhaustive search covers the other designated deletions. There is no hypothesis on the triangles or phases of the exterior matchings.

In the signed star permutation, the five aligned rings are negative fixed points. The other two form a transposition whose sign is negative by the [axis parity identity](README.md#a-parity-condition-in-all-orders). This gives just one normalized pair of stars. Label the axes 0 and 1 and the rings by consecutive pairs starting at 2. For the colors selected by the even endpoint at axis 0, the partners of axis 1 are 3, 5, 7, 9, 11, 14, 13 in that order.

## Three partitions suffice up to relabeling

Fix the deletion at 0. A partition consists of its singleton and five triples. The following rows give the six block masks in vertex order, with vertex zero as the low bit.

| Partition | Singleton | Five triple masks |
| --- | ---: | --- |
| 1 | 1 | 1058, 16576, 38912, 8204, 784 |
| 2 | 1 | 8720, 53248, 1216, 44, 2306 |
| 3 | 1 | 16450, 43008, 4144, 1036, 896 |

Permute the five aligned rings and flip their ends independently. On the four remaining endpoints use a power of the signed star four-cycle. These operations preserve the two stars and act independently, giving $5!\,2^5\,4=15{,}360$ relabelings. The invariant matching crosses every tested cut of all three partitions. For each moving color pair, count the relabelings under which either member closes a singleton–triple or two-triple cut. This loss depends only on its matching orbit under the group. For a fixed representative partition, the fraction of group elements causing a loss equals the fraction of matching pairs in the orbit causing it. All fibers of the orbit map have the same size.

| Orbit | Size | Relabelings lost for partition 1 | Partition 2 | Partition 3 | Covers a displaced-to-displaced orbit |
| --- | ---: | ---: | ---: | ---: | --- |
| a | 1,280 | 1,344 | 1,632 | 1,728 | yes |
| b | 7,680 | 2,368 | 3,344 | 2,624 | yes |
| c | 7,680 | 2,112 | 2,128 | 1,568 | |
| d | 1,920 | 1,024 | 1,216 | 768 | |
| e | 3,840 | 2,304 | 1,216 | 1,984 | |
| f | 1,280 | 2,112 | 1,680 | 2,112 | |
| g | 960 | 1,536 | 2,432 | 2,304 | |
| h | 768 | 960 | 9,920 | 2,880 | yes |
| i | 7,680 | 1,920 | 2,192 | 2,432 | |

The first five types meet an aligned ring at axis 0. The last four meet a displaced ring. The [matching enumerator](five_stars.py) enumerates all 33,088 admissible normalized row choices, partitions them into orbits under explicit generators, and tests closed cuts directly by matching partners. The loss columns count relabelings ruled out by a row in that orbit.

Write the same nine lower-case letters for the multiplicities in a full palette. Five rows are aligned and two displaced. Exactly two exterior edge orbits join the two displaced rings. Thus $a+b+c+d+e=5$, $f+g+h+i=2$, and $a+b+h=2$. Among the 291 nonnegative integer profiles satisfying those equations, at least one loss column has weighted sum at most 15,296. At least **64 relabelings** of the corresponding partition therefore work for that palette. The kernel proves the integer inequality, the union bound, and the implication from the surviving cuts to wild number ten. The finite orbit table is checked by the standalone enumerator. [Lean proof](FiveAligned.lean)

Swapping the two axes inverts the signed star permutation. Flipping the last ring conjugates its four-cycle to its inverse and preserves the other five signed cycles. This sends deletion at 1 to the proved normalized case. The two inequivalent moving deletions are represented by vertices 2 and 12.

## Checking moving deletions

For a prescribed moving deletion, the checker first fixes the normalized matching of the color pair at ring 5. Relabelings preserve both stars, the deletion and this first color pair. There are 11 first-row representatives for deletion 2 and four for deletion 12. Independently, a projected matching with spokes on different rings consists of a path of length 1, 2, 3, or 6, with a cycle on the remaining rings when needed. These give 12, 15, 20 and 120 supports. Every support has 32 endpoint realizations, one independent choice at each of the five degree-two rings.

For the unassigned colors, discard matchings conflicting with used edge orbits. An unused orbit available to only one color must occur in its matching. If a partition works for all surviving rows, it certifies that branch. Otherwise choose a partition that works for the assigned colors. Any counterexample must include a remaining row that defeats this partition. Branch on the first such color and retain just its safe options in later branches. Exhausting every matching in one color is also sufficient. When three colors remain, the exterior masks of two determine the exact required mask of the third. All matching variants are retained. If every sampled partition fails on an actual completion, search the entire space of five triples. [Search](witness-branches.cpp) · [Verification workflow](../../../.github/workflows/two-fixed-five-aligned.yml)

**Both moving-deletion checks are complete.** With deletion 2, all 5,344 initial matchings were covered in 553,596,299 search nodes. With deletion 12, the same 5,344 were covered in 225,618,724 nodes. For each deletion, the sum of the individually verified orbit sizes equals the independent initial-matching count. Together with the fixed-axis proof, this proves the stated result for all sixteen deletions. [Completed run and reconciliation](https://github.com/NOELOO6/wild-number/actions/runs/47072596020)

For four aligned rings the remaining three rings form a positive three-cycle by star parity, giving frame 14. Rotation permutes the three displaced rings and a simultaneous flip exchanges their sides. The four aligned rings may be permuted and flipped independently. Swapping the axes and reversing the three-cycle preserves the stars. Hence vertices 0, 2 and 8 represent all deletions. The exhaustive checker covers this family. It uses one of 19 first-row representatives for root 0, 19 for root 2, and 18 for root 8. In the last case both spokes of the selected color use one ring. A support then consists of a six-cycle or two disjoint triangles on the remaining six rings, giving $(60+10)2^6=4{,}480$ admissible matchings.


All eighteen four-aligned shards succeeded. The orbit sizes reconciled to 5,344 admissible first matchings for deletion 0, 5,344 for deletion 2 and 4,480 for deletion 8, in 937,058,704, 1,302,357,069 and 1,559,364,371 search nodes, respectively. Each of the 19, 19 and 18 first-row representatives occurred exactly once for its deletion. These three marked types cover all sixteen vertices. At least two rings must be displaced by star parity, so four and five constitute the entire family with at least four aligned rings. [All shards and final reconciliation](https://github.com/NOELOO6/wild-number/actions/runs/47075100357)

## Three aligned rings and two transpositions

Suppose the star permutation fixes three rings and transposes the other four in pairs. Parity forces one transposition to have positive sign and the other negative. The normalized partners are $4,2,7,9,11,14,13$ in the order used above (frame 7). **Every deletion gives wild number ten for every completion of these stars.** For root 0 the ten completed shards checked all 30 first-row representatives exactly once. Their orbit sizes sum to 5,344 admissible matchings, agreeing with the independent path-support count above. The searches visited 1,611,018,271 nodes. Deletion 2 also passed all ten shards, with all 30 representatives accounting for 5,344 initial matchings across 2,315,245,102 nodes. The signed star permutation interchanges the first two rings without changing endpoint signs. Exchanging those rings and applying the given involution carries this marked type across vertices 2, 3, 4 and 5. For deletion 6 all thirteen shards exhaust the 39 representatives exactly once. Their orbit sizes total 4,480, matching the independent first-row count, and the searches visit 3,676,424,803 nodes. Permuting the three equal signed fixed rings and applying the involution covers vertices 6 through 11. For deletion 12 the twelve completed shards cover all 35 representatives exactly once. Their positive orbit sizes total 5,344 first matchings, agreeing with the independent count, across 2,579,952,290 search nodes. The negative transposition acts as a four-cycle on vertices 12 through 15. This accounts for the last four deletions. [Paired-frame search](https://github.com/NOELOO6/wild-number/actions/runs/47097263805)

The passage between the two fixed vertices works at any order. On moving endpoints let $z$ be the ring involution and $p$ the signed star permutation. Swapping the two axes replaces $p$ with $p^{-1}$. The group generated by $p,z$ is abelian. Choose an origin on each orbit and send $g$ times the origin to $g^{-1}$ times the origin. Inversion preserves its stabilizer, making this an involution. It reverses $p$ and commutes with $z=z^{-1}$. Choosing a prescribed moving endpoint as one origin also fixes that endpoint and its ring partner. This relabels the family of all compatible colorings, so the same fixed-axis result applies after swapping axes. [Lean reversal theorem](FixedAxisReversal.lean)
