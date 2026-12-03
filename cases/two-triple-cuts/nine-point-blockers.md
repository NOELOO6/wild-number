# Twelve additional triples can be avoided in a connected nine-point frame

Open three triples of a K51 layout. Assume that merging all nine points makes every color connected. Among the 280 subdivisions into three triples, **at least one simultaneously avoids every rooted forbidden triple and any twelve further specified triples**. In particular, if at most twelve distinct triples can cut off a color through the exterior beyond those already forbidden at the root, some subdivision connects every color.

Here a triple cuts off a color when it is a union of whole components of that color after opening the nine points. Every opened component touches the nine points by the hypothesis. After subdivision a disconnected graph on the three new blocks has an isolated block, which gives exactly this cut criterion. [Three-block cut proof](transversal-frames.md)

The number twelve is sharp using only the local restrictions on rooted matchings. There is a system of nine proper partial color matchings with three ordinary edges per color, yielding 27 distinct rooted triples. Thirteen additional triples meet every subdivision that avoids those 27. Lean checks properness, both counts and all subdivisions in that example. Realization of its thirteen additional triples as exterior cuts in a common K51 coloring is a separate problem. [Lean example](NineObstruction.lean)

On the [explicit K51 coloring with no winning single swap](two-block-trap.md), there are 29 ways to choose three original blocks whose merger connects all colors. Eight satisfy the twelve-triple condition. Opening blocks 0, 1 and 6 gives just six additional triples, thirteen rooted triples and 129 winning subdivisions. The originally displayed nine-point frame has seventeen additional and nineteen rooted triples, and still has 42 winners. The criterion is sufficient. [All 29 frames](check_two_block_trap.py)

## Blocking all subdivisions

Write B for the family of bad triples and b for its size. One triple occurs in ten subdivisions, so blocking all 280 requires b ≥ 28. A full star comprises all 28 triples containing one point. The finite classification gives a second useful criterion.

* Every blocker of size at most 33 contains a full star.
* At size 34 the only further possibility is the family of all triples containing at least two points of a fixed four-set. It blocks because four points cannot be assigned to three triples with at most one per triple.

Here is the search for both the classification and the twelve-triple theorem. Pick a point x of maximum bad degree d, so b ≤ 3d and d ≥ 10. Construct the graph J on the remaining eight points by allowing an edge yz precisely when xyz is good. Thus d = 28 − |J|. On the 56 triples avoiding x, join two when they are disjoint and the remaining two points form an edge of J. The bad triples avoiding x must cover the edges of this graph: each edge represents a subdivision whose block at x is good. Conversely, covering every edge blocks all subdivisions.

For the unstructured classification, a non-star has d ≤ 27 and b ≤ 34. For the rooted theorem there are at most 27 rooted triples. Only a color whose root mate is in the nine-set can contribute, and each such color has at most three ordinary matching edges within the other eight points. A fourth would close the root and all nine in that color. A given point occurs in at most 11 rooted triples: three with that root mate and at most one from each of the other eight mates. Therefore b ≤ 39 and d ≤ 23 in a hypothetical blocker with twelve additional triples. This also excludes full stars.

For each of the 12,346 graph isomorphism types on eight points, enumerate vertex covers with at most min(budget, 3d) − d entries, with budget 34 or 39. At every other point y the cover may include at most d − (7 − degree_J(y)) triples through y. Branch on a vertex: either include it or include all its neighbors and exclude it. A matching in the residual graph gives a lower bound on the remaining cost. Once a point has exhausted its degree allowance, all neighbors of its remaining incident triples are forced. Supersets of a cover cannot decrease its required number of additional triples. In the size-34 classification every surviving leaf already has size 34.

## Pricing the additional triples

For a candidate cover take any subset U of the nine points, of size u. Within U each root color can supply at most min(3, floor((u−1)/2)) matching edges, and only colors with mate in U contribute triples contained in U. At a specified point the other u−1 mates contribute at most one each. Every excess beyond these vertex capacities must be paid for by the twelve additional triples, each with three vertices. Also there are at most three rooted triples on any pair. Thus at most 3·binom(u,2) rooted triples meet U in two or more points.

For the final bounds, restrict the bad family to triples meeting U in at least h points, for h = 1, 2 or 3. For each possible root mate v, make a graph of all opposite pairs available in this restricted family. The number of rooted triples it can supply is at most the smaller of three and its matching number. Sum these nine bounds. Every remaining cover has some choice of U and h, or one of the simpler capacity bounds, which requires at least thirteen additional triples. Different certificates may use different U and h.

## Replay

The checker generates the eight-point graphs by adjoining vertices. It refines by degree profiles and tests every permutation within the resulting classes. The sum of the orbit sizes from the computed automorphism groups is 268,435,456, the full labeled eight-point graph count. The low-budget classification inspects 11,507 pivot types and 80,399 search nodes. The rooted theorem inspects 11,488 pivot types and 307,430 search nodes. All computations use integers. [Finite checker](nine_point_blockers.cpp)

```sh
c++ -std=c++20 -O2 -Wall -Wextra -Werror cases/two-triple-cuts/nine_point_blockers.cpp -o /tmp/nine-point-blockers
/tmp/nine-point-blockers
verification/graph-bounds.sh rooted-k51
```

The finite enumeration proves the lower bound on additional triples. Lean verifies the sharp local example, and the connected-frame interpretation uses the cut equivalence. To finish unrestricted K51 using this criterion, one would still need to exhibit a frame in which the exterior produces sufficiently few distinct additional triples, or prove directly that its bad triples leave an unblocked subdivision.
