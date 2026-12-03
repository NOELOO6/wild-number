# A rainbow five-set through every prescribed vertex

In any proper edge coloring of K16 with fifteen colors, **every vertex lies in a five-set whose ten edges have distinct colors**. Moreover, that five-set extends to six points using at least thirteen of the fifteen colors. As a result, after the [rainbow six-set case](README.md), it suffices to study K16 colorings containing a six-set with exactly one or two doubled colors and no tripled color.

Fix a vertex $v$. For a five-set through $v$, let $D$ count the colors that occur twice inside it. Each color is a matching, so none can occur three times and $0\le D\le5$. Let $n_i$ count the five-sets with $D=i$.

- There are 1,365 five-sets through $v$.
- Fix one color. Of the 28 pairs of its edges, seven have $v$ as an endpoint and each of those extends to twelve five-sets through $v$. Each of the other 21 pairs extends to precisely one such set, by adding $v$. The total over fifteen colors is $\sum i n_i=15(7\cdot12+21)=1,575$.
- Fix two colors. Their union consists of disjoint even alternating cycles. If $v$ lies in a four-cycle, add any of the twelve other points to that cycle. Otherwise the five consecutive vertices of the cycle in each of the five positions containing $v$ are distinct five-sets. In both cases each of the two colors occurs twice. Consequently $\sum \binom{i}{2}n_i\ge5\binom{15}{2}=525$.

If $n_0=0$, the first two counts give $n_2+2n_3+3n_4+4n_5=210$. Multiply by five and subtract twice the count of pairs of repeated colors. The result is $3n_2+4n_3+3n_4\le0$. But then $4n_5=210$, an impossibility.

On any rainbow five-set each of the ten internal colors uses three edges from base vertices to outside vertices. Consequently the eleven possible extensions have exactly thirty repeated-color incidences between them. Some extension repeats at most two colors. The five new edges have distinct colors, so the resulting six-set has no color occurring three times. If there is no extension with zero or one repeat, **at least three** have exactly two.

### Three extensions of a rainbow five-set

Suppose every six-set uses at most thirteen colors. For an outside vertex $x$, let $d(x)$ count how many of its five edges to the rainbow set use a color already in the set. Every $d(x)$ is at least two, and the sum over the eleven outside vertices is thirty. If at most two values were two, the sum would be at least $2\cdot2+9\cdot3=31$. Thus **every rainbow five-set has at least three distinct outside vertices with exactly two repeated colors**. The [Lean counting theorem](HighColorSix.lean) proves the sum for arbitrary rainbow sets in finite matching factorizations and the three-extension bound for K16.

Each of these outside vertices has one of five possible stars up to relabeling. Put the two repeated colors at spoke positions 0 and 1, and number the ten internal edges of the five-set in increasing lexicographic order starting at 0. The colors on the other three spokes come from the five missing colors and can be renamed freely. The two repeated colors have 33 ordered possibilities. Swapping the two repeated positions and permuting the other three positions gives the following five classes. [Lean orbit check](FiveStarOrbits.lean)

| Repeated edge numbers at positions 0 and 1 | Normalized pairs | Pattern on six vertices |
| --- | ---: | --- |
| 4, 1 | 3 | Alternating four-cycle |
| 4, 2 | 6 | Five-vertex path |
| 4, 7 | 12 | Five-vertex path |
| 4, 9 | 6 | Four-vertex path and a separate edge |
| 7, 8 | 6 | Two three-vertex paths |

Choosing the two positions and naming the other three colors multiplies each count by $10\cdot60=600$. The four-cycle row already guarantees ten wild edges. Consequently any K16 counterexample would require at least three of the other four kinds around every rainbow five-set, counted with multiplicity.

## Five six-point patterns, of which three remain

Up to relabeling points and colors, the one-repeat case has a single pattern. [The completed C++ search](one-repeat.md) rules it out as a counterexample. In the two-repeat case fix the first color on edges 01 and 23. The second repeated color can be chosen from the following four possibilities. All other edges in the six-set have different colors.

| Second pair | Shape of the four repeated edges together |
| --- | --- |
| 02 and 13 | [An alternating four-cycle, settled](two-cycle.md) |
| 02 and 14 | A path on five vertices |
| 02 and 45 | A path on four vertices and a separate edge |
| 04 and 25 | Two paths on three vertices |

There are 45 possibilities for an individual repeated color on six labeled points. The Lean check enumerates every pair of those choices without a shared edge. Relabeling the displayed representatives and exchanging the two colors covers all 765 possibilities. The fourteen-color case and the four-cycle case are settled. Proving the ten-edge bound for every completion of the other three rows would settle K16. The singleton used in a solution could depend on the coloring, so the same reduction alone would still leave K15 open.

Call an outside vertex good here if its six edges to the base avoid both repeated colors. The base misses two colors. Each missing color has at least two good outside partners, since at most four outside vertices can be partners of base vertices in the repeated colors. For the four patterns in the table, respectively, there are **0, 440, 52 and 86** possible labeled stars at a good vertex that uses *both* missing colors while avoiding a known six- or seven-point win. These are counts of individual stars. They do not assert that any such star extends to a counterexample. [Independent Lean enumeration](TwoStars.lean)

## Every K16 counterexample must contain a five-vertex path

**It suffices to handle colorings containing a six-set with thirteen colors in which the four repeated edges form a path on five vertices.** The sixth vertex is isolated among those four edges. In the normalized labeling the repeated pairs are 01 and 23 of the first color, 02 and 14 of the second. The coloring may also contain other two-repeat shapes elsewhere.

Indeed, suppose a counterexample has no such path on any qualifying six-set. The earlier reduction supplies a two-repeat six-set. The alternating four-cycle case is already settled. If every remaining six-set has two disjoint three-vertex paths, the single-shape search below supplies a solution. Otherwise there is a base consisting of a four-vertex path and a separate edge. In this last case the search allows both remaining shapes on all other six-sets. All three ways of choosing the good outside partners are exhausted.

| Partners at the selected base | Labeled seeds | Next-order extensions | Last order reached |
| --- | ---: | ---: | ---: |
| Two dual partners | 1 at order 8 | 11 at order 9 | 9 |
| One dual and two single partners | 4,321 at order 9 | 3 at order 10 | 10 |
| Four single partners | 158,797 at order 10 | 0 at order 11 | 10 |

The four-single-partner rows cover 44 position configurations. The mixed-partner search has 3,689 representatives at order nine. All four shards ran each partner configuration on the same revision with base shape 2 and allowed shapes 2 and 3. To reproduce an individual shard, compile the [search](two_cycle.cpp) with `-std=c++17 -O3 -DFULL_PROFILES` and pass the shard index, 4, 2, the partner mode (2, 1 or 0), and `2,3`. Lean verifies the starting reduction and the counts of possible dual stars. The extension search is exhaustive C++ with a written reduction. [All four shards and all three partner configurations](https://github.com/NOELOO6/wild-number/actions/runs/47031523521) · [Lean star counts](SingleShape.lean)

## Every counterexample must realize all three remaining shapes

A counterexample to the ten-edge bound would have to exhibit **all three** of the following configurations on six vertices, each using thirteen colors with two doubled colors. The four repeated edges form a five-vertex path, a four-vertex path with a separate edge, and two disjoint three-vertex paths, respectively. The three six-sets may overlap.

The five-vertex path is forced by the preceding result. If only that shape occurs, the single-shape check below supplies ten wild edges. If the four-vertex path with a separate edge is missing, take a two-three-vertex-path base and allow both that shape and the five-vertex path throughout the coloring. If the two-three-vertex-path shape is missing, take a four-vertex path plus edge as the base and allow it and the five-vertex path throughout. The following exhaustive runs cover both possibilities. Each checked all four shards and all three partner configurations.

| Base in the mixed case | Labeled eight-point seeds with two duals | Labeled nine-point seeds with one dual | Labeled ten-point seeds with four singles | Eleven-point extensions across all three searches |
| --- | ---: | ---: | ---: | ---: |
| Four-vertex path plus edge | 0 | 41,281 | 2,356,771 | 0 |
| Two three-vertex paths | 74 | 167,540 | 4,808,324 | 0 |

[Five-vertex path and four-vertex path plus edge](https://github.com/NOELOO6/wild-number/actions/runs/47031752251) · [Five-vertex path and two three-vertex paths](https://github.com/NOELOO6/wild-number/actions/runs/47031719029)

## A counterexample must realize at least two different shapes

The five-vertex path must occur together with a four-vertex path plus an edge, or with two disjoint three-vertex paths, on another six-set in the same coloring. Indeed the preceding argument forces the five-vertex path, and the exhaustive search with the five-vertex path as its only admitted shape closes the remaining single-shape case.

In the two-dual-partner search, just two extensions reached ten vertices and neither extended to eleven. With one dual partner, six extensions reached ten and none reached eleven. With four single partners, the checker covered all 66 position configurations and found no eleven-point extension. All four shards completed all three configurations. [Five-vertex path replay](https://github.com/NOELOO6/wild-number/actions/runs/47031255263)

## If every two-repeat six-set has the same shape

Consider a putative counterexample where every thirteen-color six-set with two doubled colors has the same shape. Such a six-set exists by the reduction above. Pick one as a base. For the three open shapes, in table order, **272, zero and two** of the earlier dual stars (good outside vertices carrying both absent colors) remain possible. For the two-paths shape the two surviving labeled stars agree on a spoke color at the same base vertex. They cannot both occur. These counts use the six other deletions from the seven-set formed by adjoining the star. [Lean classifier and counts](SingleShape.lean)

For the four-vertex path with a separate edge this forces four distinct outside partners, two for each absent color. For two three-vertex paths, a replay of the case with one dual and two single partners produced 96 labeled nine-point seeds and 28 representatives. None extended to ten vertices. Thus four distinct single partners are needed here as well. A candidate coloring with more than one two-repeat shape is outside this conditional argument.

The four-single-partner searches also close both cases. Therefore **ten wild edges suffice when all thirteen-color six-sets with two doubled colors have the four-vertex path plus edge shape, or when all have the two three-vertex paths shape**. Here are the counts of labeled ten-vertex seeds for the four-single-partner configuration. Every shard tried its representatives up to relabeling and found zero extensions to eleven vertices.

| Only permitted shape | Position configurations | Seeds on shards 0, 1, 2, 3 | Total |
| --- | ---: | --- | ---: |
| Four-vertex path plus edge | 44 | 3,451 · 28,700 · 3,524 · 1,577 | 37,252 |
| Two three-vertex paths | 39 | 22,119 · 18,175 · 27,481 · 2,642 | 70,417 |

[Four-vertex path plus edge replay](https://github.com/NOELOO6/wild-number/actions/runs/47030997893) · [Two three-vertex paths replay, all three partner configurations](https://github.com/NOELOO6/wild-number/actions/runs/47031016498)

To reproduce the searches, compile `two_cycle.cpp` with `-O3 -std=c++17 -DFULL_PROFILES -DCROSSCHECK`. For example, the arguments `0 1 3 1 single-shape` replay the mixed-partner configuration for two three-vertex paths. The cross-check compares the shape classifier with component counting on all 765 choices of the two repeated pairs. The manual workflow accepts the `single_shape` switch, or a comma-separated list of allowed shapes in the `shapes` input. [Exhaustive search](two_cycle.cpp)

## The count for larger even orders

For even $n\ge16$, the same argument gives at least
$$\frac{(n-1)(n-2)(n-6)(n-16)}{24}$$
rainbow five-sets through any vertex of a minimum proper coloring of Kₙ. Indeed $1_{D=0}\ge 1-D+\tfrac25\binom D2$ holds for $0\le D\le5$. The sum of $D$ through the vertex is $5(n-1)(n-2)(n-4)/8$ by the same count of pairs of disjoint edges in one matching. The pair lower bound is $5\binom{n-1}{2}$. The integrality argument above handles the zero lower bound at $n=16$.

For K16, [the Lean proof](HighColorSix.lean) starts from an arbitrary minimum proper coloring and a prescribed vertex. It constructs a rainbow five-set through that vertex and proves the existence of the six-set with at least thirteen colors and no color used three times. The proof transports the [rooted incidence counts](RootedFive.lean) through the alternating-cycle classification, [counts repeated colors](RootedRainbow.lean), then uses [the integer argument](FindRainbow.lean). It uses Lean’s native evaluator for the finite cycle tables. Run `bash verification/graph-bounds.sh rainbow-k16` from the repository root with Lean 4.19.0. The earlier [standalone checker](RainbowFive.lean) also checks the numerical implications. The larger-order formula above is a written argument.


## Four normalized bases and the last partner configuration

A graph theorem now specifies exactly what the finite searches must supply. An upper bound of ten for a base using at least fourteen colors, together with the same bound on all four specifically initialized thirteen-color bases, implies `Exact g 10` for an arbitrary minimum proper K16 coloring. The proof extends the permutation of the six vertex labels to sixteen vertices and transports legal wild lines and all fifteen connecting paths back to the original graph. [Lean reduction to the finite searches](NormalizedSearch.lean) · [Invariance of the bound under arbitrary vertex and color permutations](../../../verification/exact/RelabelBounds.lean)

The four shapes come from 765 placements of two unordered, edge-disjoint two-edge matchings on six labeled vertices. The orbit sizes under the 720 vertex permutations are 45 for the alternating four-cycle, 360 for the five-vertex path, 180 for the four-vertex path plus an edge, and 180 for the two three-vertex paths. Lean proves the reduction from an arbitrary minimum proper coloring of K16 and any prescribed vertex. It finds an ordered six-set through that vertex with no tripled color. Either at least fourteen colors appear, or precisely two colors are doubled and a vertex permutation takes one of the four base patterns to their four edges. The proof identifies the matching-edge count before and after relabeling the six vertices. A further theorem gives a permutation of the entire fifteen-color palette that makes all fifteen base edges agree with the search initializer, including the colors of the eleven single edges. [Full base normalization](CanonicalBase.lean) [Graph-level reduction](ShapeReduction.lean) · [Color multiplicities on six vertices](ColorShapes.lean) · [Finite orbit proof](SixShapes.lean)

Taking the four-vertex path plus an edge as the base, the case with one good dual partner and two single partners allows all three noncycle shapes on every other six-set. It produced 311,149 labeled nine-vertex seeds. Of their extensions, 93 reached ten vertices and none reached eleven. The two-dual case had already closed even with all four shapes allowed. A second one-dual search requiring an additional partner carrying both missing colors also ended before eleven, even when all four shapes were allowed. The final four-single-partner search closes the case. [Complete K16 proof and replay](exact.md) [One-dual run with all noncycle shapes](https://github.com/NOELOO6/wild-number/actions/runs/47031869548) · [Unrestricted one-dual check with the additional partner](https://github.com/NOELOO6/wild-number/actions/runs/47033624780) · [Two-dual argument](two-patterns.md)
