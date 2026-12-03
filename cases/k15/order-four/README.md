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


**Every K16 completion admitting a Klein four-group has wild number ten after every K15 deletion.** All 26 prescribed-deletion checks on the other eight types passed. For every root the two totals agree with the independent census. In particular, a counterexample completion with a nonidentity symmetry fixing any vertex can have only two vertex symmetries in total. The identity is counted. [Klein verification and independent censuses](https://github.com/NOELOO6/wild-number/actions/runs/47055440788)

| Action | Marked vertex representatives | Orbit covers | Labeled palettes |
| --- | --- | ---: | ---: |
| V00004 | 0 | 147,249,311,454,264 | 596,145,077,059,584 |
| V00023 | 0, 12 | 29,111,814,936 | 2,336,520,241,152 |
| V00113 | 0, 12, 14 | 0 | 0 |
| V00222 | 0, 8, 12 | 930,515,400 | 237,126,942,720 |
| V01122 | 0, 8, 10, 12 | 0 | 0 |
| V02221 | 0, 4, 8, 12 | 8,508,888 | 88,232,951,808 |
| V20013 | 0, 12, 14 | 0 | 0 |
| V21112 | 0, 8, 10, 12, 14 | 669,088 | 7,383,220,224 |
| V40003 | 0, 12 | 26,629,560 | 44,280,152,064 |

For the free action the independent census gives 147,249,311,454,264 weighted orbit covers and 596,145,077,059,584 labeled palettes. Five original shards verified 96,375,150,052,368 covers and 393,933,059,063,808 palettes. The sixth shard timed out. Its three first-level representatives were divided into sixteen disjoint second-level shards. All sixteen passed for the marked deletion and the final job reconciled their 50,874,161,401,896 covers and 202,212,017,995,776 palettes. The two contributions sum to both original census totals. The equivariant relabelings permute the four regular orbits and cover every vertex deletion. [Original census and five shards](https://github.com/NOELOO6/wild-number/actions/runs/47055440788) · [Sixteen replacement shards and reconciliation](https://github.com/NOELOO6/wild-number/actions/runs/47073293578) · [Refined checker](klein-refine.cpp)

**A K15 counterexample completion has at most two vertex symmetries, including the identity.** The previous order obstructions force all its nonidentity symmetries to be commuting involutions. Any two distinct ones would generate one of the nine Klein actions just excluded. Only the trivial group and a single involution remain. Lean checks the group-cardinality implication and the arithmetic joining the free-action shards. The exhaustive search over realizable palettes is in C++. [Lean reduction](TwoGroupObstruction.lean)

### A rigidity theorem at every even order above eight

In a minimum coloring on more than eight vertices, two commuting color-permuting involutions, each fixing exactly two vertices, must coincide. To see this, a two-fixed involution fixes just one color. At each moved point, the edge to its image has this color, since the involution exchanges its endpoints. Commuting vertex permutations induce commuting permutations on colors, so each preserves the other's unique fixed color. The two colors therefore agree. Off the union of their two fixed pairs the vertex permutations equal the same color matching. Their product fixes at least $N-4>N/2$ vertices, forcing the product to be the identity. This explains the zero census counts for V00113, V01122 and V20013 without a computer search. Lean proves the theorem for the graph coloring itself using only the three foundational axioms. [Lean proof](TwoFixedRigidity.lean)

With exactly two fixed vertices, a separate parity identity for the two fixed-vertex stars eliminates 24 of their 45 signed cycle types. It also forces at least two exchanged color pairs to take the fixed vertices to different rings. [Parity proof and remaining types](../two-fixed/)

## Arbitrary two-color redraws of an eightfold coloring

**After any proper redraw of any two colors in a K16 coloring with a symmetry of order eight, every deletion still has wild number ten.** For two eight-cycles the exhaustive check gives the stronger conclusion that for a prescribed vertex and chosen color pair, one partition works for every way of redrawing that pair. A pair of perfect matchings decomposes into alternating even cycles. On each cycle the colors can be swapped independently. Fix one cycle unchanged to remove the simultaneous global swap of the two color names.

The six shards tested 438,528 symmetry-reduced palettes and all 46,045,440 choices of a color pair in them. Their symmetry weights account for all 1,709,056 original labeled palettes for the marked vertex. For every pair, one of 512 partitions survived every reassignment. If the permutation has only one eight-cycle, its fourth power instead fixes eight points; the invariant bipartition persists in at least thirteen colors after a two-color redraw. The theorem allowing three exceptions to an invariant bisection applies. [Exhaustive redraws](https://github.com/NOELOO6/wild-number/actions/runs/47056318394) · [Redraw checker](redraw.cpp) · [Invariant halves with exceptions](../../k16/three-exceptions/)


## Redrawing several matching colors

**After an arbitrary proper recoloring of any three matching colors of a K16 coloring admitting a vertex symmetry of order eight, every vertex deletion has wild number ten.** The exhaustive two-eight-cycle check covered 199,530,240 choices of three colors among 438,528 representative palettes. Their symmetry weights account for all 1,709,056 labeled palettes for the prescribed deletion. With a single eight-cycle, the fourth power fixes eight vertices and gives an invariant bisection. At least twelve colors still obey that bisection after the redraw, so the existing three-exception theorem covers every deletion. [Completed census and totals](https://github.com/NOELOO6/wild-number/actions/runs/47060227659) · [Every deletion with three exceptions](../../k16/three-exceptions/)

**If the symmetry has two eight-cycles, every deletion also has wild number ten after an arbitrary proper redraw of four matching colors.** The checker exhausted 598,590,720 choices of four colors across 438,528 representative palettes. The weighted palette count agrees with the independent census of 1,709,056. The four-color statement for a symmetry with just one eight-cycle remains open. [Final four-color totals](https://github.com/NOELOO6/wild-number/actions/runs/47060380911)

Choose a set of colors of a completed K16 coloring and keep every other matching. Properness forces each redrawn edge to lie in the union of the chosen matchings. For a proposed partition of a prescribed deletion into five triples, a redrawn matching could close a two-block cut only if its edge union has a perfect matching on each side. Lean proves that excluding this on all fifteen cuts and testing all unchanged colors gives ten wild edges for every compatible redraw. [Lean theorem](../rooted-search/UnionRedraw.lean)

The [finite checker](union-redraw.cpp) tests marked sets of colors in the two-eight-cycle census. First it compares the colors of all pairings on the smaller sides of cuts, then tests both sides by an independent matching recurrence. When those tests leave a set of colors unresolved, it enumerates the perfect matchings in their union. Branching on the row containing the least available edge at vertex zero covers every proper factorization up to names of colors. Witnesses may differ between branches. The final fallback examines all five-triple layouts for a fully specified recoloring. The hosted replay checks its totals against the independent eight-cycle census. [Verification workflow](../../../.github/workflows/order-eight-union-k15.yml)

## A bound on the entire residual group

The vertex-symmetry group of a K15 counterexample completion has **at most sixteen elements**. Its nonidentity elements are involutions with at most four fixed vertices: six and eight were solved, and the half-size bound excludes larger fixed sets. The group is abelian. Any element fixing one point fixes its entire group orbit by commutativity. Therefore, whenever the union of selected orbits has more than four points, evaluation at one point per orbit embeds the group as a set in the product of those orbits. Lean proves this general orbit-product bound for finite abelian actions. [Orbit-product theorem](OrbitBaseBound.lean)

If one orbit has more than four vertices, evaluating there bounds the group size by that orbit size, at most sixteen. Otherwise add distinct orbits until their sizes sum to more than four. Before the last orbit the product of the sizes is at most four, since their sum is at most four. The last orbit also has size at most four. This proves the bound.

Equality forces either a transitive action, already solved for K15 deletions, or four orbits of size four. Indeed, an orbit of size four together with any smaller orbit gives a bound of at most eight. If all orbit sizes are at most two, accumulate points up to a sum greater than four; the product bound is at most eight. The orbit sizes are powers of two by the orbit-stabilizer theorem. In the four-orbit case each point stabilizer has order four and distinct orbit stabilizers intersect trivially. Each stabilizer therefore acts as the Klein type V40003, fixing one four-point orbit pointwise and acting regularly on each of the other three.


For a free elementary abelian action of order eight there are two regular eight-point orbits; use the same three-bit translation on both. Every deletion has wild number ten. All 39 marked initial classes passed, giving 15,109,309,348 weighted covers and 242,219,574,016 labeled palettes, in agreement with the separate count. [Independent census and completed check](https://github.com/NOELOO6/wild-number/actions/runs/47057148729)

For four orbits of size four in rank four, the pairwise complementary two-dimensional stabilizers determine the whole action up to coordinates. Use the first two quotient planes as coordinates $a,b$ on the group. The third quotient map has two invertible restrictions and can be written $a+b$ after choosing bases. The fourth can then be written $a+Tb$, with $T$ and $I+T$ both invertible. On the three nonzero vectors of the binary plane $T$ has no fixed point. Its two possible three-cycles are conjugate by changing the common basis. Thus one action, with translations $a,b,a+b,a+Tb$ on its four planes, suffices. The checker keeps four separate marked positions, one for each plane.


**Rank four is excluded.** Independently counting the four-plane action gives 864 orbit covers and 262,656 labeled palettes. The search reproduces these totals separately for each of the four designated planes, and every palette has a winning partition. Along with the orbit-product bound and the vertex-transitive case, the symmetry group of any K15 counterexample completion consequently has order at most eight. [All four marked-plane verdicts](https://github.com/NOELOO6/wild-number/actions/runs/47058317753)

For rank three, every transitive orbit is a coset space of a subspace of the three-dimensional binary vector space. Enumerate multisets of subspaces whose quotient sizes sum to sixteen. A nonzero element fixes the whole quotient exactly when it belongs to its stabilizer. Requiring its total fixed count to be zero, two or four leaves 162 multisets. The 168 changes of binary basis reduce these to eight types, including the already checked action on two regular eight-point orbits. [Subspace classification](rank-three.py)


**The rank-three calculation alone bounds a counterexample completion to at most four vertex symmetries.** All eight rank-three actions are now excluded. The seven remaining types passed all 27 prescribed-deletion checks, with every weighted count equal to the independent census. Two of the types admit no palettes. The five others have 4,078,080, 193,536, 46,393,344, 20,791,296, and 90,464,256 labeled palettes respectively for T1-3-5, T1-15-51-85-105, T3-5-9-17, T3-5-17-105-105, and T3-5-17-129. Together with the two-regular-orbit result, this rules out any subgroup of order eight in the residual elementary abelian group. The Klein calculation above excludes the last possible group of order four. [All rank-three verdicts](https://github.com/NOELOO6/wild-number/actions/runs/47058408035) · [Free rank-three verdict](https://github.com/NOELOO6/wild-number/actions/runs/47057148729)
