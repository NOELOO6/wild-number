# The Wild Number Conjecture for Minimum Proper Edge Colorings of Complete Graphs

Let ρ be an edge coloring of the complete graph K<sub>n</sub>, and let E<sub>c</sub> be the edges of color c. The **wild number** of ρ is the minimum size of a set W of edges such that the spanning graph with edge set E<sub>c</sub> ∪ W is connected for every color c.

Dawkins, Nappo, Tong, and Zimbizi conjecture that every proper edge coloring using the minimum number of colors has the following wild number for n ≥ 3. [Original paper, §6](https://arxiv.org/html/2610.22142v1#S6)

> **wld<sub>ρ</sub>(K<sub>n</sub>) = ⌊4⌈n/2⌉/3⌋**

Preprint: [Zenodo (DOI: 10.5281/zenodo.24764105)](https://doi.org/10.5281/zenodo.24764105) · All versions: [10.5281/zenodo.24764104](https://doi.org/10.5281/zenodo.24764104)

## Results by graph size

### Results proved in this repository

| Complete graph | Conjectured | Status | Proof or bounds |
| --- | ---: | --- | --- |
| K₁₃, K₁₄ | 9 | ✅ Solved in Lean | [End-to-end theorem](verification/exact/K13K14.lean) · [Proof and credits](cases/k13/) |
| K₁₅ | 10 | Partial | 10–11 · [Any counterexample completion has at most two vertex symmetries](cases/k15/order-four/) · [Every deletion if a color commutes with twelve others](cases/k16/eight-pairs/two-residual.md) · [Exact after any three-color redraw of an order-eight completion](cases/k15/order-four/#redrawing-several-matching-colors) · [Four-fixed involutions with two two-ring pairs](cases/k15/four-fixed/) · [Two-fixed involutions with at least four aligned rings, or three and two transpositions](cases/k15/two-fixed/five-aligned.md) · [Two-fixed involutions with five triangle-bearing projected pairs](cases/k15/two-fixed/#projecting-the-remaining-edges-onto-seven-rings) · [Exact for every deletion under an involution with six fixed vertices](cases/k15/six-fixed/) · [Exact for every deletion of a completion with a nonidentity symmetry of odd order](cases/k15/order-three/) · [Four winning deletions per rainbow six, vertex-transitive completions and fourteen rooted searches](cases/k15/rooted-search/) · [Two score-40 splits on one rooted seven-set suffice](cases/k15/endgame/parity40.md#two-narrow-splits-on-the-same-rooted-seven-set-guarantee-ten-wild-edges) · [At most one ordinary cut while protecting any three colors](cases/k15/pair-cuts/named-root.md) · [All remaining cuts through one triple](cases/k15/pair-cuts/one-sided.md) · [844 clear layouts through any triple](cases/k15/pair-cuts/prescribed.md) · [Protect any six colors while clearing ordinary cuts](cases/k15/pair-cuts/six-prescribed.md) · [Two-triple cuts and a cycle-type criterion](cases/k15/pair-cuts/) · [All five-color redraws of perfect one-factorizations](cases/k16/perfect-redraw/) · [Exact for Steiner colorings](cases/k15/steiner/) · [K15](cases/k15/) |
| K₁₆ | 10 | Proved by exhaustive search | [Full argument and replay](cases/k16/rainbow-six/exact.md) · [Lean reduction](cases/k16/rainbow-six/NormalizedSearch.lean) · [Final four-shard search](https://github.com/NOELOO6/wild-number/actions/runs/47031856344) |
| K₁₇, K₁₈ | 12 | ✅ Solved in Lean | [End-to-end theorem](verification/exact/K17K18.lean) · [Counting proof](cases/k17/) |
| K₁₉, K₂₀ | 13 | Partial | 13–14 · [All invariant halves of ten](cases/k20/invariant-halves/) · [K19 families](cases/k19/) · [General bound](cases/one-extra/) |
| K₂₁, K₂₂ | 14 | Partial | 14–15 · [Graph bounds](cases/one-extra/) · [Exact for all invariant team partitions](cases/k21/three-point-teams/) · [Exact cyclic cases](cases/k21/) |
| K₂₃ | 16 | Proved by counting | [Eight-point split and exact spectral certificate](cases/eight-core/) · [Lean moment inequalities](cases/eight-core/Moments.lean) |
| K₂₄ | 16 | Proved by counting | [Proof and exact rational certificate](cases/k24/) · [Lean certificate](cases/k24/CutPrices24.lean) |
| K₂₉ | 20 | Proved by counting | [Eight-point split and exact spectral certificate](cases/eight-core/) · [Lean moment inequalities](cases/eight-core/Moments.lean) |
| K₃₀ | 20 | ✅ Solved in Lean | [End-to-end theorem](cases/k30/Exact30.lean) · [Counting proof and certificate](cases/k30/) |
| K₃₅ | 24 | Proved by counting | [Repair with one or two excluded triples](cases/absorption/two-block-sources.md) · [Lean endpoint alternatives](cases/absorption/ExcludedPairs.lean) |
| K₃₆ | 24 | ✅ Solved in Lean | [End-to-end theorem and counting proof](cases/k36/) |
| K₆ₘ for every m ≥ 5 | 4m | ✅ Solved in Lean | [Infinite-family theorem](cases/sieve/SixFamily.lean) · [First values](cases/sieve/#orders-divisible-by-six) |
| K₄₁, K₄₉, K₅₀ | 28, 33, 33 | Proved by counting | [Marked components with a random reserved set](cases/absorption/marked-components.md) · [Lean matching signatures](cases/absorption/PlantedTriples.lean) |
| K₄₇ | 32 | Proved by counting | [Prescribed pair and singleton proofs](cases/absorption/conditioned.md) · [Exact checker](cases/absorption/small_components.py) · [Lean partition identities](cases/absorption/PartitionMoments.lean) |
| K₅₃, K₅₄ | 36 | ✅ Solved in Lean | [End-to-end theorem](cases/absorption/mean-cuts/Exact53.lean) · [Counting proof](cases/absorption/mean-cuts/) |
| K₅₅, K₅₆ | 37 | Proved by counting | [Cuts at a prescribed singleton](cases/absorption/singleton.md) · [Lean endpoint criterion](cases/absorption/AbsorbEdge.lean) |
| K₅₇, K₅₈ | 38 | Proved by counting | [Forest sieve and long-component proof](cases/two-triple-cuts/forest-sieve.md) · [Exact checker](cases/two-triple-cuts/forest/verify.py) · [Lean alternating inequality](cases/two-triple-cuts/ForestSieve.lean) |
| K₆₅, K₇₁ | 44, 48 | ✅ Solved in Lean | [End-to-end theorems for both odd orders and their even successors](cases/absorption/two-leaves/LeafExact.lean) · [Common endpoint proof](cases/absorption/two-leaves/) |
| K₅₉, K₆₀ | 40 | ✅ Solved in Lean | [End-to-end theorem](cases/absorption/two-leaves/Exact59.lean) · [Counting proof](cases/absorption/two-leaves/#a-weighted-count-at-k59) |
| K₆₁, K₆₂ | 41 | ✅ Solved in Lean | [End-to-end theorem](cases/absorption/mean-cuts/Exact61.lean) · [Counting proof](cases/absorption/mean-cuts/#one-prescribed-vertex-at-k61) |
| K₆₇, K₆₈ | 45 | ✅ Solved in Lean | [End-to-end theorem](cases/absorption/single-leaf/Exact67.lean) · [Counting proof](cases/absorption/single-leaf/#the-fourth-moment-at-k67) |
| K₇₃, K₇₄ | 49 | ✅ Solved in Lean | [End-to-end theorem](cases/absorption/single-leaf/SingleExact.lean) · [Counting proof](cases/absorption/single-leaf/) |
| K₆₃, K₆₄ | 42 | Proved by counting | [Subdivision loss across three moments](cases/two-triple-cuts/subdivision-loss.md) · [Lean pair-incidence bound](cases/absorption/PairIncidence.lean) |
| K₆₉, K₇₀ | 46 | Proved by counting | [Longer components and simultaneous six-sets](cases/two-triple-cuts/remaining-regions.md) · [Lean packing theorem](cases/two-triple-cuts/CommonSixes.lean) |
| K₇₅, K₇₆ | 50 | Proved by counting | [Overlapping two-triple cuts](cases/two-triple-cuts/) · [Exact checker](cases/two-triple-cuts/six_sets.py) · [Lean overlap inequality](cases/two-triple-cuts/DisjointSixCredit.lean) |
| Other K₂₅ through K₅₂ | ⌊4⌈n/2⌉/3⌋ | Partial | Conjectured value or one more · [General bound](cases/one-extra/NearRange.lean) · [Cyclic K23 and K24](cases/k23/) · [All invariant team partitions at K25](cases/k25/five-teams/) · [Cyclic K25 and K26](cases/k25/) · [Cyclic K27 and K28](cases/k27/) · [Sparse rooted cuts below K77](cases/sieve/#sparse-rooted-cuts-below-k77) |
| Every Kₙ with n ≥ 77 | ⌊4⌈n/2⌉/3⌋ | ✅ Solved in Lean | [Uniform theorem](cases/sieve/AllLarge.lean) · [Proof for n ≥ 155](cases/sieve/ExactLarge.lean) |
| K₇₇, K₇₈ | 52 | ✅ Solved in Lean | [End-to-end theorem](cases/sieve/ExactTrimmed.lean) |
| K₇₉, K₈₀ | 53 | ✅ Solved in Lean | [End-to-end theorem](cases/sieve/ExactSplit.lean) |
| K₈₁, K₈₂ | 54 | ✅ Solved in Lean | [End-to-end theorem](cases/sieve/ExactJoint.lean) |
| K₈₃ through K₁₅₄ | ⌊4⌈n/2⌉/3⌋ | ✅ Solved in Lean | [End-to-end theorem](cases/sieve/ExactRange.lean) · [Counting argument](cases/sieve/) |

The conjecture holds for **every order from K53 onward**. Between K53 and K76 the proofs combine written counting arguments with exact finite checkers, with end-to-end Lean theorems at K53, K54, K59, K60, K61, K62, K65, K66, K67, K68, K71, K72, K73 and K74. From K77 the uniform theorem is verified end to end in Lean. [K53](cases/absorption/conditioned.md) · [K55–K56](cases/absorption/singleton.md) · [K57–K58](cases/two-triple-cuts/forest-sieve.md) · [K73–K74 Lean theorem](cases/absorption/single-leaf/) · [Uniform theorem](cases/sieve/AllLarge.lean)

The exact theorems start with an arbitrary minimum proper coloring and prove both bounds. Run `./verification/graph-bounds.sh exact` to replay them. K13–K14, K17–K18 and the 526 odd base orders from 155 to 1205 use Lean’s native evaluator for finite calculations. Lean’s ordinary kernel checks the full K77–K154 interval, every order from 1207 upward, and the infinite family K₆ₘ for m ≥ 6. [Full interval theorem](cases/sieve/ExactInterval.lean) · [Verification guide](verification/)

Combining the original K6 and K12 results, the K18 theorem, the K24 counting proof and the infinite Lean theorem gives **wld(K₆ₘ) = 4m for every minimum proper coloring and every m ≥ 1**. At K24 the count guarantees 33,258,864,925 winning partitions. Lean verifies the finite certificate and several graph inequalities. The remaining counting steps are given in the written proof. [K24 proof and verification](cases/k24/) · [Lean theorem from K30 onward](cases/sieve/SixFamily.lean)

Lean proves that every K30 coloring has at least 2,211,739,995,828,567 winning partitions into ten triples. Its finite checks use the native evaluator. [K30 counting proof and replay](cases/k30/)

All affine K16 colorings admit an optimal layout for any prescribed singleton. Lean verifies a catalogue of 645 affine partners and proves that every compatible normalized palette has a winning layout. [Affine proof and certificate](cases/k16/affine/)

Every K16 coloring preserving a division into two halves attains wild number ten, with at least 256 winning layouts for each prescribed singleton. Four invariant teams of four or eight invariant pairs also suffice. This covers every imprimitive K16 partner group for any prescribed singleton, and deleting it gives the corresponding K15 result. [Eight pairs](cases/k16/eight-pairs/) [Two halves](cases/k16/invariant-halves/) · [Four teams](cases/k16/four-teams/)

At K32, all colorings that preserve four teams of eight attain 21 wild edges for every prescribed singleton. The same construction settles their K31 restrictions. [Four-team proof and Lean certificate](cases/k32/four-teams/)

At K23 and K29, any two prescribed vertices can be attached to the same exterior in two ways so that every color connects in at least one of them. At least 40,795 and 32,037 exterior partitions per million admit this choice. [Two assignments and exact counts](cases/absorption/two-leaves/orientations.md)

At every order, the conjectured wild-edge budget connects all colors except possibly one. Any failed color has precisely two components. On K21, K27, and K33 this can be achieved while every rooted triple cut is clear. [Uniform one-failure theorem and exact counts](cases/two-triple-cuts/one-failure/)

At K51, **34 wild edges connect every color** whenever the coloring has at most 1,050 distinct rooted triples. This includes every proper redraw of up to 25 colors of any Steiner triple-system coloring. It also covers every extension built from a minimum coloring on 25 vertices and any two labeled one-factorizations on the other 26. The maximum of 950 for that entire family is attained. [Construction and Lean example](cases/two-triple-cuts/distinct-repair-cover.md#changing-all-colors-of-an-embedded-steiner-subsystem) An embedded 25-point Steiner subsystem allows all 25 associated colors to change under the subsystem condition. [Subsystem theorem and explicit Lean certificate at 750](cases/two-triple-cuts/distinct-repair-cover.md#changing-all-colors-of-an-embedded-steiner-subsystem) The same result holds at K52 when one deletion meets the condition. [Distinct-triple theorem and verification](cases/two-triple-cuts/grouped-socket-regions.md) For any specified K51 color, there is a layout with at most four other disconnected colors and fifty different exchanges that connect the chosen color while preserving every connected color. Without the four-color limit, 331 such exchanges are guaranteed. [Joint count of old failures and repairs](cases/two-triple-cuts/conditional-repairs.md) For unrestricted K51–K52, the conjectured 34 wild edges connect all colors except possibly one. The layout can be chosen with at least 366 ordinary exchanges repairing the sole failure, or 404 at K52 if the singleton can move. After seeing the layout, choose any six initially connected colors. At least eighteen repairs preserve all six. For any five colors at least 76 repairs preserve them, and for any four at least 134. [Cross-shore proof and verification](cases/two-triple-cuts/shore-geometry.md) A separate layout has both failed shores on at least four triples and 450 ordinary repairs (456 with the singleton). [Weighted forest proof](cases/two-triple-cuts/four-shore.md) Another layout has at least eleven repairs after which every remaining failure has a component on one or two triples. [Simultaneous destination bound](cases/two-triple-cuts/socket-transfers.md) A separate one-failure layout can keep any fifteen prescribed colors connected at K47, eleven at K49 and nine at K51. [Prescribed-color bounds by order](cases/two-triple-cuts/series-repairs.md#choosing-which-color-can-fail) At K45–K46 and K39–K40 the corresponding bounds are two and four excess components across all colors. [Forest sieve and exact thresholds](cases/two-triple-cuts/near-long.md)

At unrestricted K51, prescribe any triple closed with the root. A second triple can be chosen so that merging the six points connects all colors. When the prescribed triple has a single color label, at least five of the nine exchanges between the two triples repair every initially disconnected color, and each initially connected color rules out at most two exchanges. Any two such colors can therefore be protected together. In a connected nine-point frame one can avoid all rooted triples and any twelve additional triples. An explicit K51 layout resists every single swap but admits 42 winning nine-point subdivisions. [Six-point reduction](cases/two-triple-cuts/planted-six.md) · [Twelve additional triples](cases/two-triple-cuts/nine-point-blockers.md) · [Coloring and 42 repairs](cases/two-triple-cuts/two-block-trap.md)

At any vertex outside the alternating squares, the K51 deletion and K52 both attain 34 if the total number of alternating squares and six-cycles avoiding that vertex is at most 250. [Mixed-cycle theorem and certificate](cases/two-triple-cuts/mixed-cycles.md)

Deleting any K52 vertex on at most one alternating square gives wild number 34 at that K51 deletion. [Single-square proof](cases/two-triple-cuts/one-root-square.md) K52 also has value 34 if it has at most 250 alternating squares, or if every vertex has at least 1,226 distinct rooted triples. All three results allow arbitrary alternating six-cycles. [Proof for a prescribed square-free vertex](cases/two-triple-cuts/maximal-root.md) · [Square count and minimum-density proofs](cases/two-triple-cuts/square-budget-free-sixes.md) · [Choosing a deletion by its square count](cases/two-triple-cuts/chosen-root.md) [Short-cycle theorems and certificates](cases/two-triple-cuts/short-spectra.md) [The 221-type extension](cases/two-triple-cuts/square-free-cycles.md) · [Allowing up to 113 alternating squares away from the deleted vertex](cases/two-triple-cuts/square-budget.md) · [All K52 colorings with at least 4,369 alternating squares](cases/two-triple-cuts/many-squares.md)

Every perfect one-factorization of K52 and every one of its K51 deletions has wild number 34. This covers the maximum rooted-triple count of 1,275 under the Hamiltonian-pair hypothesis. [Class theorem and exact checker](cases/two-triple-cuts/hamiltonian-factorizations.md)

The wild number of Wolfe’s perfect one-factorization of K52 and of all 52 vertex deletions is 34, verified end to end in Lean. [Construction and three witness layouts](cases/two-triple-cuts/wolfe52.md) · [All 4,096 normalized lifts of Wolfe’s starter](cases/two-triple-cuts/wolfe-lifts.md)

For every K51 coloring, one can select a connected nine-point frame where at least 43 of the 84 triples can be split off while preserving every color. Any obstruction in that selected frame contains one of 137 minimal families. [Uniform frame selection](cases/two-triple-cuts/hub-selection.md) · [Blocker catalog and pair tests](cases/two-triple-cuts/blocker-catalog.md)

Every connected nine-point frame at K51 with at most fourteen distinct exterior-only bad triples has a winning subdivision. In an explicit proper coloring, seventeen suffice to block all 280 subdivisions of a chosen frame, even though the starting layout has just one failed color. A different layout proves wild number 34 for this deletion and its K52 completion. For every singly labeled rooted triple, a starting layout and one exchange can be chosen to repair every original failure and remove every rooted obstruction simultaneously. Newly disconnected colors with larger components remain possible. [Fourteen-triple guarantee and blocked frame](cases/two-triple-cuts/exterior-nine.md) · [Root-free exchange](cases/two-triple-cuts/planted-root-free-repair.md) · [Denser colorings and the choice of the planted triple](cases/two-triple-cuts/dense-sources.md)

At K43–K44, the conjectured edge budget connects every color except possibly one, and that color has exactly two components if disconnected. [Counting proof and verified arithmetic](cases/one-extra/piece-moments/)

At every even order from K16 onward, a qualifying set of four, five or six vertices can be prescribed in advance. At least 1% of the exterior triple partitions send every component of every color to that set. Leaving one terminal as a singleton then requires one path test per color. This also gives a prescribed set through the root for every odd order from K15. [Prescribed-set theorem and verification](cases/prescribed-core/)

Every coloring from K15 through K82 admits a common exterior that leaves six to eight vertices to regroup within the conjectured budget. Whether one split works for every color remains open at the partial orders. [Reduction and checked examples](cases/one-extra/#the-remaining-six-to-eight-vertices)

At each odd order immediately below a solved multiple of six, contracting an incident wild edge of an even optimum leaves at most two pieces per color. One edge repairs every case with at most two distinct cuts. For three cuts, the precise obstruction is a choice of three pairwise disjoint sides. [Reverse-deletion theorem](cases/one-extra/#deleting-a-vertex-from-an-optimal-even-solution)

For a fixed choice of points to rearrange, the repository gives a general bound on how many colors can block every move. The sharp bounds are four colors for three points and thirteen for four. With five chosen points, every proper subset of the palette can work while the full palette fails, even on K15. [Theorems, examples and repairs](cases/regrouping/slots/)

At each remaining order through K76 there are explicit families of minimum colorings for which one layout stays optimal under simultaneous alternating-cycle switches. Examples include 2³² colorings on K19 and 2³⁵⁹ on K75 with fixed vertex labels. [Construction and Lean theorem](cases/regrouping/cycle-families/)

Whenever an odd coloring has three equal teams and each color matches its home team internally and the other two across, it attains the conjecture. The construction covers K21, K27, K33, K39, K45 and K51, and gives at least 2,700 distinct K15 layouts. [Three-team theorem and Lean certificates](cases/three-teams/)

The conjecture holds at every odd order when the color partners generate a solvable group. It also holds for reflection colorings of every finite odd group, including nonabelian groups. Binary vector-space translation colorings and all their one-vertex deletions also attain it. Lean checks explicit witnesses for the five-by-five plane at K25–K26 and the five-dimensional binary space at K31–K32. [Solvable partner groups](cases/group-colorings/solvable.md) · [Group constructions and proof by order](cases/group-colorings/)

A counterexample at K15, K19, K21, K23, K25, K29, K31, K37 or K43 would have to generate the full alternating or symmetric group on the vertices. At every odd order, all other primitive partner groups are covered, including the projective action at K33. [Primitive group reduction and catalogue replay](cases/group-colorings/primitive/) · [K33 incidence proof](cases/k33/projective/)

A K15 counterexample must also generate A16 after completion. At K22, K26, K34, K38 and K46 any counterexample generates the full symmetric group. [Even partner groups and catalogue replay](cases/group-colorings/primitive-even/)

The standard round-robin coloring attains the conjectured value for every order n ≥ 3. [Uniform constructions in Lean](cases/regrouping/CyclicOrders.lean)

### Results from other sources

| Complete graph | Wild number | Status | Source |
| --- | ---: | --- | --- |
| K₃, K₄ | 2 | ✅ Solved | Dawkins et al. |
| K₅, K₆ | 4 | ✅ Solved | Dawkins et al. |
| K₇, K₈ | 5 | ✅ Solved | Dawkins et al. |
| K₉, K₁₀ | 6 | ✅ Solved | Dawkins et al. |
| K₁₁, K₁₂ | 8 | ✅ Solved | Dawkins et al. |
| All n ≥ 155 | ⌊4⌈n/2⌉/3⌋ | Earlier large-order result | @aadrianvv |

Dawkins et al. proved the exact values through K₁₂ and the general lower bound. The partition argument of @aadrianvv established the large-order threshold before the Lean proof here. [Original paper, Theorems 3.4–3.5](https://arxiv.org/html/2610.22142v1#S3.SS3) · [Large-order proof record](https://github.com/1337isnot1337/solved-conjectures/issues/155)

## Verification

The verification guide lists the commands and dependencies for each proof, including checks that use Lean’s native evaluator. [Proof replay](verification/) · [Research reports](reports/) · [K15 coloring solver](examples/search.md)
