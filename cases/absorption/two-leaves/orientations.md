# Two assignments of the same leaves at K23 and K29

In every minimum proper coloring of **K23 or K29**, prescribe any two distinct vertices `x,y`. There is a partition of the other vertices into triples and a pair of host vertices `u,v` for which **every color connects in at least one of two layouts**. Both layouts use the same trees on the triples. One adds `xu,yv`, the other `xv,yu`. They use the conjectured 16 or 20 wild edges. The remaining question is whether one assignment connects all colors simultaneously. At least **40,795 partitions per million** at K23 and **32,037 per million** at K29 admit the two assignments. [Graph theorem](TwoLeaves.lean) · [Finite counts](TwoLeafNumbers.lean)

Draw the trees on the triples first. For one color, call a component remote if it contains neither `x` nor `y`. Every remote component contains at least one triple, since its vertices are all in the free triples. A remote component is proper if it omits at least one free triple. Charge a color three units when it has four or more components. Otherwise charge one unit per proper remote component.

If the total charge is at most two, every color has at most three components. Choose two host points meeting all proper remote components across the palette. When there are two components to meet, take a point from each. When there is one, both choices can be the same. A remote component containing every free triple automatically contains both hosts. Thus every component meets one of the four endpoints in every color.

With four endpoints in at most three components, two endpoints already meet. If the first assignment joins edges `xu` and `yv`, its two edges connect exactly when an old component meets both endpoint pairs. The same test applies to the second assignment. Each pair among the four endpoints joins the two new edges in at least one of the assignments. This proves the color-by-color alternative; the test in Lean also covers repeated hosts. [Exact connectivity criterion](TwoLeaves.lean)

## Counting the charge for a prescribed pair

Complete the coloring by adding the root in each missing color. The root is a leaf in each color and does not change connectivity among ordinary vertices. The three singleton terminals are now the root and the two marked vertices. No matching can use more than one of their three internal edges, and those three edges have three distinct colors. In a uniform perfect matching on the augmented graph, each such edge has probability `1/n`. Every pair of matchings with the same prescribed internal terminal edge, or with no internal terminal edge, can be carried to each other by a permutation fixing all three terminals. Match their external terminal partners first, then their remaining pairs. Since the random free-triple partition is invariant under these permutations, the sum of the expected charges over the actual palette equals `n` times the expectation for a uniform perfect matching and one fixed layout.

Count pairings with at most three components by their terminal partition and the number of triples in each component. The number of connected pairings on a list of labeled blocks is its total pairing count minus the pairings for every proper possible component of the first block. For each choice use the connected count inside that component and the unrestricted count outside. A multinomial coefficient assigns the labeled triples to components. Components without terminals are ordered by size, dividing by two when two such components have the same size.

For each matching with at most three components, subtract its charge from three. Summing these savings and assigning zero savings to the remaining matchings gives the exact mean total charge. Markov's inequality shows that a fraction at least one minus one third of that mean has charge at most two. The two replays use different distinguished blocks for the connected-pairing recurrence. Both use exact integers. [Independent counting replay](counts.py)

| Odd order | Successful exterior partitions per million, at least |
| ---: | ---: |
| 17 | 143,190 |
| 23 | 40,795 |
| 29 | 32,037 |
| 35 | 62,882 |
| 41 | 105,403 |
| 47 | 146,993 |
| 53 | 183,015 |
| 59 | 212,554 |
| 65 | 236,206 |
| 71 | 255,017 |

The corresponding color-by-color alternative holds on the even completions with the same wild edges, since the extra vertex is a leaf. Run `./verification/graph-bounds.sh two-leaf-orientations` from the repository root.
