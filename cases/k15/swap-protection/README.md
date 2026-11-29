# Repairing the last failed color at K15

Suppose a partition into five triples connects fourteen colors, and its remaining color has exactly two components. A single exchange of ordinary vertices between the two components can repair that color and leave at most one new failure. If no exchange wins outright, there are at least **three** such exchanges when the smaller component has six ordinary vertices, and at least **two** when it has three. In the six-vertex case there is also a single exchange that repairs the color while preserving **any five** of the fourteen previously connected colors chosen in advance. These are two separate guarantees. The unrestricted wild number of K15 is still between 10 and 11. [Example where all single exchanges fail](../../regrouping/single-swaps.md#a-single-ordinary-six-set-can-also-block-every-exchange)

Any newly failed color has exactly two components. In the original labeling, exchanging two points changes that color's matching by exchanging the two partners. Adding the edge between the two exchanged points would recover every old connection, since either new partner edge can be reached through that additional edge. A single extra edge can join at most two components. The transition can therefore be applied again from the new layout.

## The two kinds of cut

Complete each color to a perfect matching on 16 points by adding the root. The five triples and the singleton root form six groups of odd size. A matching-closed union contains an even number of groups. A disconnected drawing therefore has a closed union of two groups, either the root and a triple or two ordinary triples. When the color has exactly two components there is exactly one such union. Label the ordinary side as the first two triples in the six-vertex case, or put the triple alongside the root first in the three-vertex case. [Cut classification](../../k16/last-two/GraphCuts.lean)

For an ordinary cut there are 54 exchanges across it. In the following table, inner and outer count the failed matching's edges whose endpoints lie in one triple, inside and outside the six vertices respectively. There are six shapes. For a rooted cut there are five shapes and 36 exchanges. Shapes are classified by the edge multiplicities between the six groups, with loops included. Renaming the triples on each side permits the indicated group permutations. Once their multiplicities agree, corresponding edges can be paired and their ports relabeled within each triple. The checker generates all 2,027,025 perfect matchings and tests the representatives against all shapes. [Enumeration and price verification](check.cpp)

| Inner | Outer | Exchanges repairing the failed color | Exchanges transferring failure if none wins, at least |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 54 | 15 |
| 0 | 0 | 54 | 13 |
| 0 | 2 | 54 | 17 |
| 2 | 1 | 48 | 5 |
| 2 | 0 | 52 | 11 |
| 2 | 2 | 44 | 3 |

## Preserving five named colors

Let an initially connected matching have \(h\) edges within the three outside triples, counting only edges whose ends lie in the same triple. Of the 54 exchanges it can lose connectivity on at most \(6+2h\). Checking every initially connected matching gives the sharp individual maxima 6, 8, 10, 12 as \(h\) ranges from 0 through 3. The fourteen other colors are edge-disjoint. After excluding the failed color they have just \(9-\mathrm{outer}\) such edges between them. Therefore five named colors together spoil at most \(30+2(9-\mathrm{outer})\) exchanges. This is strictly less than the repair count in five of the six rows. [Lean calculation](FiveSwap15.lean)

In the last row equality would be required. To block all 44 repairs the five colors must use all seven remaining internal outside edges, each reach its damage bound on the 44 repairs alone, and never block the same repairing exchange twice. For each eligible opponent encode the exchanges it blocks and the seven edges it uses by one set of coordinates. Of the 1,749,600 initially connected matchings, 16,320 are edge-disjoint from the exceptional failed matching and reach equality. They give 8,272 distinct coordinate sets. Five cannot partition the 51 coordinates. To check this, choose a least frequent uncovered coordinate, try every set containing it, and discard all sets intersecting the chosen one. The C++ search visits 284,029 nodes. A separate implementation in Lean regenerates the moves, the eligible opponents and the exact-cover verdict. [Lean certificate](FiveSwapCheck.lean) · [C++ checker](check.cpp)

## Leaving at most one new failure

For each failed shape give a nonnegative integer weight to each repairing exchange, setting all other weights to zero. Let \(S\) be the total and \(m\) the largest weight. For each other matching the checker bounds the sum of the weights of the exchanges it spoils by a constant plus signed prices on its eight edges. In a full factorization these fourteen matchings use every available edge exactly once. Summing the resulting inequalities bounds total damage by \(B<2S\). This implies some positively weighted exchange breaks at most one other color. If no exchange wins, the weight on exchanges breaking exactly one is at least \(2S-B\), giving at least \(\lceil(2S-B)/m\rceil\) distinct choices. The five rooted shapes in certificate order give 2, 3, 2, 2 and 4 choices. [Price tables](prices.txt) · [Lean summation theorem](SwapCharge.lean)

From the repository root, run `./verification/graph-bounds.sh k15-swap-protection`. Lean checks the finite five-color calculation and the general signed-price summation. The independent C++ program checks both sets of results, including the eleven shape-specific price tables.
