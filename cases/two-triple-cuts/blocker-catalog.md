# Which obstructions can occur in a selected nine-point frame?

Every K51 deletion has a connected nine-point frame with at most 41 bad triples. If it has no winning subdivision, its bad triples contain one of exactly **137** inclusion-minimal blocking families up to relabeling. Here a blocking family meets each of the 280 subdivisions into three triples. These are combinatorial possibilities. The exterior of a single proper coloring imposes further restrictions. [Uniform selection](hub-selection.md) · [Color constraints](exterior-nine.md)

| Number of triples in the minimal family | 28 | 34 | 35 | 37 | 38 | 39 | 40 | 41 | 42 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Isomorphism classes | 1 | 1 | 2 | 17 | 5 | 17 | 46 | 48 | 148 |

An unlisted size below 42 has zero families. Including size 42 extends the following moment tests to frames of every size.

## Pair tests for a winning split

For each pair of sockets e let dₑ count the bad triples containing it. Let b count all bad triples and put Mⱼ=Σₑ binom(dₑ,j). Each triple and pair is counted once across the whole palette. Every blocked frame satisfies

- M₂ ≥ 150 and M₃ ≥ 90.
- 2M₂+3b ≥ 420.
- If b ≤ 41, at least six different pairs have dₑ ≥ 5. Some socket belongs to at least fifteen bad triples.

There is only one way to have M₂ below 168 before taking supersets. Take the forty triples meeting a fixed four-set A in an even number of points. These form a blocking family by parity. Every blocked family with M₂ below 168 consists of this family alone or with a single additional triple. Its pair degrees on A–A, A–outside and outside–outside pairs are 5, 3 and 3 before the addition. Each additional triple increases M₂ by at least nine, so two additions already reach 168. In particular, if one can exclude this parity obstruction, 168 replaces 150.

The finite catalog gives all the inequalities on minimal families through 42. They persist on enlarging a family. For b≥43, Σdₑ=3b and binom(d,2)≥3d−6 give M₂≥9b−216≥171. For b≥42, binom(d,3)≥3d−8 gives M₃≥9b−288≥90. The parity case attains both the 150 and 90 bounds. For context, minimum vertex degree criteria for perfect matchings in sufficiently large three-uniform hypergraphs were proved by Kühn, Osthus and Treglown. The finite search here checks the nine sockets and the pair statistics directly. [Matchings in 3-uniform hypergraphs](https://arxiv.org/abs/1009.1298)

## Exhaustion and verification

Place a socket of maximum bad degree last and use the existing eight-vertex pivot graph enumeration. Its ordinary vertex-cover search is run with a total size cap of 42 and the exact maximum-degree constraints. For an inclusion-minimal family, each member must be the unique bad triple in some subdivision, so a minimal cover must already occur at a terminal leaf. At a leaf test this condition for every member. The cap search emits 6,428 leaves including label duplicates. A separate checker reconstructs their bad triples and tests isomorphism. It uses degree and pair-degree profiles to limit possible images, then checks the pair counts and each triple on the assigned vertices. Every leaf matches exactly one stored representative and each representative occurs. The checker independently inspects every subdivision for blocking and minimality. Lean checks the moment bounds and exceptional parity structure on all 285 representatives, together with the inequalities for large families. [Enumeration](nine_point_blockers.cpp) · [Independent comparison](check_blocker_catalog.py) · [Representatives and Lean bounds](BlockerCatalog.lean)

## Pricing pairs of bad triples

Take a uniform nine-point frame and let I be the indicator of coarse connectivity. Controlling E[I M₂] below 150 P₉ would give a winning subdivision for the coloring. Equivalently, if Pboth is the probability that splitting off either of two uniformly chosen intersecting triples with two common sockets preserves all colors, then E[I M₂]=756(P₉−2P₆+Pboth). There are 36 socket pairs and 21 choices of two different third sockets per pair. The two preservation indicators each imply coarse connectivity. The mixed criterion above gives the alternative sufficient inequality 2E[I M₂]+252(P₉−P₆)<420P₉.

There is an exact count for the terms witnessed by a single color. For two triples sharing a pair, their common refinement splits the sockets into cells of sizes 2, 1, 1 and 5. After opening all sockets, each connected component must attach to sockets of just one cell. Assign the fourteen ordinary triples and the singleton root to those cells. Within each cell count the perfect matchings that connect all its blocks after merging that cell's sockets. The components attached to the sockets uniquely determine the assignment. For three triples sharing a pair, the corresponding cell sizes are 2, 1, 1, 1 and 4. Summing over 51 colors yields upper charges of **1.470971** for M₂ and **0.118032** for M₃, rounded upwards. These include frames connected in the witness color alone. Terms witnessed by different colors are still needed. [Exact matching count and independent enumeration on ten vertices](same_color_pairs.py)
