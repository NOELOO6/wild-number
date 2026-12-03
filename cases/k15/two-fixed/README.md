# An involution fixing two vertices

In a one-factorization of K16, suppose an involution fixing two vertices permutes the colors. It exchanges the other fourteen vertices in seven pairs, called rings. **At least two of the seven exchanged color pairs must attach the fixed vertices to different rings.** Exactly 21 signed cycle types occur for the two fixed-vertex stars. The unrestricted two-fixed-vertex case for K15 remains open.

## A parity condition in all orders

Write a and b for the two fixed vertices and m for the number of rings. Duncan and Ihrig describe the matching induced by a two-fixed-point involution. There is exactly one fixed color. It joins a to b and joins the two vertices of every ring. All other colors form exchanged pairs. Choose a low and a high endpoint in each ring. From each color pair select the color whose edge at a meets a low endpoint. This selects m colors and labels them by the m low endpoints. [Duncan and Ihrig, §2](https://doi.org/10.1216/rmjm/1022009279) · [Lean fixed-color and moving-edge theorems](../order-four/TwoFixedRigidity.lean)

Let B count the high endpoints joined to b by a selected color. Each high endpoint has degree m in the selected matchings. Let T count selected edges between two high endpoints. Between any two distinct rings there are two mixed high-to-low edges. The involution interchanges them, so exactly one has a selected color. No edge inside a ring is selected. Counting incidences at the high endpoints gives

$$m^2=2T+\binom{m}{2}+B.$$

The kernel checks the doubled identity for an arbitrary proper factorization in the normalized coordinates. The normalization labels the vertices by a, b and the pairs of endpoints, labels the fixed matching separately, and names each other color by its partner at a. [Lean proof](TwoAxisRings.lean)

At K16 the identity gives B even for **every choice of low endpoints**. If all attachments from a and b use the same ring in each color pair, they must use opposite endpoints there, and B would be seven. The rings seen from b form a permutation of those seen from a, so a single displaced ring is also impossible. At any order where all attachments stay in their own rings, the same identity requires four to divide m(m−1).

## Deleting a fixed vertex

Any winning five-triple partition after deleting a must break the involution. In an invariant partition the block containing b would be invariant, since b is fixed. Adjoining a to that block gives a closed cut in the unique fixed matching. The edge ab stays inside, and every other point of the block has its partner at its reflected point, also inside. The Lean theorem `invariant_axis_block` proves this for any invariant block containing b, at every order. Its hypotheses are stated directly for the original coloring and its automorphism. [Kernel proof](TwoAxisRings.lean)

## Finite input for further search

For each vertex x in a ring, follow the color of ax to its partner at b. The resulting permutation of the fourteen vertices commutes with the involution. It is determined by a permutation of seven rings and one bit per ring recording whether the endpoint label changes. A fixed ring must change endpoint. Relabeling the two ends of a ring toggles the two incident bits along its permutation cycle. Thus the cycle length and the parity of the changes around the cycle classify each cycle up to relabeling. Cycles of equal length and parity may be permuted. The parity theorem requires an even number of cycles with odd parity.

Direct enumeration gives 391,285 labeled star assignments in 45 signed cycle types before the parity test. It leaves 195,642 assignments in 21 types. These counts describe necessary conditions for a full coloring. For each surviving type one may mark either an axis or an endpoint in a cycle of a given length and parity. Simultaneously reversing a cycle conjugates its signed permutation to its inverse after endpoint relabeling, so swapping a and b gives equivalent fixed-vertex marks. Rotating a cycle and exchanging all its endpoint labels makes its vertices equivalent as marked star data. This gives 21 fixed and 49 moving marked types. The counts and the signed cycle class sizes can be replayed with the [enumerator](star_types.py).

## Realizations and the limitation of the two stars

Every surviving type extends to a complete one-factorization of K16. The finite certificate gives 190 complete colorings, eight to eleven for each type. Lean checks that every vertex has one distinct partner per color, every edge occurs, the involution permutes the colors, and the two stars have the advertised values. The signed cycle enumeration checks that the 21 representatives have distinct types and exhaust the parity list. [Realization theorem](StarRealizations.lean) · [Star data](star-frames.txt) · [Matching data](star-palettes.txt)

**For each type and every prescribed deletion, the two stars alone cannot determine a single winning partition.** For every partition of the fifteen surviving vertices into five triples, one of the example colorings of that same type closes a union of two blocks. To check this, record a candidate matching and example for each obstructed cut, then verify directly that all partners on the cut stay inside it. Triple masks that survive the singleton tests are compatible when they are disjoint and their union survives also. A recursive search excludes five mutually compatible triples. Lean proves that every increasing list of five disjoint triples would appear in that search and that each rejected cut is sealed by a proper coloring realizing the specified stars. Its finite checks use Lean's native evaluator. [No common partition for any of the 336 marked cases](StarLayouts.lean)

Replay the signed cycle classification with `python3 cases/k15/two-fixed/star_types.py` and both graph certificates with `bash verification/graph-bounds.sh rooted-layouts`.

## Projecting the remaining edges onto seven rings

Remove the two edges at the fixed vertices from one color in each exchanged pair. Its other six edges project to a simple graph on seven rings. An edge inside a ring belongs to the fixed color. Two edges of the same row between the same rings would reflect to each other and belong to both exchanged colors. If both spokes occupy one ring, the six other rings have degree two. If they occupy different rings, these two have degree one and the other five have degree two. Across the seven color pairs each edge of K7 occurs twice, once using equal endpoint labels and once using opposite labels.

The checker groups complete matchings first by these six projected edges and then by their endpoint parities. It tests a common partition for each group and branches over individual parity assignments and matchings when necessary. Its final fallback tries all five-triple partitions. The independent census generates six-edge subsets by degrees and counts covers of the doubled K7 by matching the complementary edge multiplicities in two independently enumerated groups. [Exhaustive matching checker](triangle-covers.cpp) · [Independent cover counts](count_supports.py)


**If at least five of the seven projected color pairs contain a triangle, every prescribed K15 deletion has wild number ten.** This holds across all 21 realizable two-star types. With seven triangles the two enumerations agreed on 32,468 projected covers. With six triangles they agreed on 1,638,332. Each number counts covers once per star representative. Checking all sixteen deletions gave 519,488 and 26,213,312 marked covers, respectively. The search refined endpoint parities whenever the initial group had no shared winning partition. Every resulting group admitted a common partition even before individual matching variants had to be split. [Seven triangle-bearing pairs](https://github.com/NOELOO6/wild-number/actions/runs/47065444881) · [Six triangle-bearing pairs](https://github.com/NOELOO6/wild-number/actions/runs/47065465418)

At every even order there is also an exact criterion and a closed count for lifting a prescribed family of projected rows to a full coloring. It uses the parity on the components of a multigraph with one edge for each pair of rings. [General lifting formula and examples](lifts.md)

If five rings are aligned at the two stars, **every deletion has wild number ten**, across all projected shapes. Three explicitly given layouts and their relabelings suffice for the fixed vertices. The moving-deletion search covers both marked orbits. [Five-aligned theorem and counts](five-aligned.md)

With exactly five triangle-bearing pairs, the independent counts agreed on **36,553,470** projected covers across all 21 star frames. All sixteen designated deletions passed on every frame, giving **584,855,520** marked covers. The checker refined 554,674,711 of these at least once and reached 657,427 phase leaves. No individual variants or exhaustive final partition searches were needed. The earlier six- and seven-triangle searches complete the “at least five” statement. [Five triangle-bearing pairs and all deletions](https://github.com/NOELOO6/wild-number/actions/runs/47067415226)
