# Extending the other thirteen-color bases

For each of the three patterns after the [four-cycle](two-cycle.md), call an outside star *good* if none of its six edges to the base uses either repeated color. Each of the two missing colors has six partners among the outside vertices. At most four outside vertices can fail to be good. Thus each missing color occurs in at least two good stars.

Mark stars using both missing colors as dual stars. The [Lean check](TwoStars.lean) gives 440, 52 and 86 possible labeled dual stars, respectively. In any full coloring avoiding a known win, one of the following three searches therefore applies.

| Mode | Hypothesis | Stars chosen |
| --- | --- | --- |
| 0 | No good dual star | Two good stars for each missing color, four distinct stars in total |
| 1 | Exactly one good dual star | The dual star and a different good star devoted to each missing color |
| 2 | At least two good dual stars | Any two of them |

There is a further [Lean check on pairs of dual stars](TwoStars.lean). For shape 2, only four unordered pairs can coexist, each with a unique possible color on the edge joining their centers. For shape 3, 198 pairs and 534 choices of that edge color survive. In both shapes the compatibility graph has no triangle, so at most two dual stars can occur. These counts use labeled base vertices and actual colors, before any symmetry reduction.

In mode 0, the search enumerates the orbits of the 225 choices of two base positions per missing color. In modes 1 and 2, the first dual star can be chosen from representatives under base symmetry. A permutation that exchanges the missing colors also exchanges the roles of the single-color stars in mode 1. In every mode the edge between each pair of chosen stars receives every compatible color, and the full set of six- and seven-vertex tests applies. Identifying equivalent seeds only renames vertices and colors. From that point there are no star restrictions. The procedure adjoins the partner of a missing color at base vertex 0 and enumerates its incident edges until a known win appears or the order reaches sixteen.

The [C++ checker](two_cycle.cpp) takes a shard index, shard count, base shape (1, 2 or 3 in the order of the [shape table](five.md)) and mode. All shards and all three modes must succeed for a conclusion about that base. A timed-out job gives no verdict.

## The capacity of a matching across a cut

For each color, the selected vertices still waiting for a partner map injectively into the complement. If their number equals the size of the complement, each new vertex must use that color on an edge to the selected set. These assertions hold for any finite perfect matching. [Lean proof](../../../verification/graph-bounds/MatchingCapacity.lean)

On sixteen vertices, a selected set of size $n$ must contain at least $n-8$ whole edges of each color. During an extension the checker records which colors are mandatory at the new vertex. It rejects a branch when there are too few incident edges left to supply them or when a required color is unavailable at all remaining positions. When only the current position can supply a color, the branch must use it there.

For the four possible pairs of dual stars in shape 2, symmetry gives one eight-vertex seed. With the capacity check, 619 nine-vertex extensions and two ten-vertex extensions survive. Neither can accept the required eleventh vertex. Reproduce this branch by running the executable with arguments `0 1 2 2`. Compiling with `-DCROSSCHECK` also compares the cached six- and seven-point tests against the direct tests at each visited node. The four matching pairs themselves are checked independently in Lean.

## Additional certified seven-point tests

The earlier endgame classification also certifies individual count profiles at scores 40 through 42. The [Lean table checker](WinningProfiles.lean) reproduces all 281 entries used by the C++ option `-DFULL_PROFILES`. Each entry records the eight doubled-color types as base-five digits. At most three edges belong to any one of the internal-triple or root-to-triple types. A doubled color using two crossing edges consumes two of the nine such edges, so at most four colors have that type. These bounds keep the encoding injective. The table includes both orders of the triples. A split closing the root with a triple receives a sentinel outside the table.

This strengthens the cut for the two disjoint three-vertex paths. Of the 198 compatible pairs of dual stars, only **174** pairs and **438** joining colors survive the full profile test. The [independent Lean count](ProfileStars.lean) checks this from the seven-point frames. For the four-vertex path and separate edge, the single dual-pair seed now has 311 nine-vertex extensions and zero ten-vertex extensions. The C++ replay uses `0 1 2 2` and the profile flag. Use `verification/replay.sh k15` with the pinned Lean version to check the profile certificate together with the underlying endgame results.

For each pair of stars, the program caches the first star's colors on subsets of four or five base vertices. It tests a joining color by inserting only the color repetitions introduced by the second star and the joining edge. The `-DCROSSCHECK` build compares sampled joining-color masks against direct examination of each edge in each subset, alongside its checks during vertex extension. The hosted workflow can run one configuration and one shard for a targeted replay.

## Choosing the next outside vertices by their missing colors

Let $A$ and $B$ be the sets of outside vertices reached by the two colors missing from the six-vertex base. Both sets have size six and the exterior has size ten. Consequently **the number of vertices carrying both colors equals two plus the number carrying neither**. If the base has zero or one good dual partners, at least two or one further dual partners, respectively, must carry a repeated color. The optional search names those vertices directly. The [Lean theorem](PartnerCounts.lean) proves the identity from the matching factorization, including its general-order version. It also shows that each common outside partner of the two repeated colors increases the guaranteed number of good partners per missing color by one.

For each good star the checker enumerates the possible bad dual stars and the permitted colors joining their two centers. A proposed bad dual needs a joining color still free at each good partner, and the joins must have at least as many colors available in total as there are partners. Two required stars must use different colors at each base vertex. For each surviving seed the checker tries all such bad stars, all joining edges and every subsequent extension. Two required partners may be named in increasing order of their six spoke colors. Their spoke vectors differ at every base position in a proper coloring. The case with two good duals uses the original extension order.

Compile with `-DFULL_PROFILES -DDUAL_WITNESSES` or select `dual_partners` in the workflow. With this option the printed seed counts include the necessary partner checks. The `-DCROSSCHECK` build compares sampled joining masks against direct coloring tests and compares each incremental extension test against its direct version. Replay the counting identities with `bash verification/graph-bounds.sh rainbow-k16`.


## Recognizing a settled case on a different six-set

On a seven-set with no tripled color, six doubled colors account for twelve edges and nine single colors account for the other nine. All fifteen colors therefore appear. If deleting a vertex leaves a thirteen-color four-vertex path plus a separate edge, both missing colors are on edges to the deleted vertex. Neither doubled color can be on those edges because the seven-set has no tripled color. The vertex is a good dual partner for that six-set. The earlier two-dual and one-dual searches already settle every coloring with such a partner. [Two-dual case](#the-capacity-of-a-matching-across-a-cut) · [Independent unrestricted one-dual search](https://github.com/NOELOO6/wild-number/actions/runs/47033624780)

The optional `-DSETTLED_DUAL` check uses this fact on every visited seven-set, including sets other than the starting base. For each vertex, it counts the doubled pairs whose four endpoints avoid it. Exactly two must remain after deletion. Their supports must intersect in two vertices that form an edge of one of the pairs. The `-DCROSSCHECK` build samples these decisions against reconstructing all twenty-one edge colors and classifying the seven deletions directly. Switch this option off when reproducing the earlier searches used to justify the test. Lean proves the equivalence between the color multiplicities on the extended set and the missing and doubled colors on the base. [Lean theorem](DualExtension.lean)
