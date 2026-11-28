# Two prescribed triples on a seven-point set

Fix the root and six ordinary points such that each color has at most two matching edges on those seven points. **Every split of the six into two prescribed triples can be completed while clearing every ordinary two-triple cut.** The completion can avoid any two additional exterior triples, including intersecting triples. It can also avoid all three triples of a prescribed exterior partition. The completion uses none of the three excluded triples.

In particular each split has two completions without a common exterior triple. Choose the first completion and exclude its three exterior triples when finding the second. At least 1,540 choices of the six points meet the hypothesis for every specified root in every one-factorization. Thus the statement applies to all ten splits on each of those choices, even to a starting triple closed together with the root. Root cuts still have to be addressed for full connectivity. [Seven-point existence theorem](../../k16/seven-count.md)

## Reduction to nine points

Call the fixed triples $A,B$ and the nine remaining points $Y$. An ordinary two-triple cut cannot close $A\cup B$, since that would put three matching edges inside the seven. For each color mark an exterior triple $T$ if the color closes $A\cup T$, $B\cup T$ or $Y\setminus T$. A partition of $Y$ avoiding all marks clears every ordinary two-triple cut. In the last case the other two exterior triples make the closed side.

For a subset $S\subseteq Y$ of size $k$, give $T$ weight $w_{|S\cap T|}$. The following table bounds the total weight of all marked triples, counting a triple once per color that marks it. The last column bounds the additional weight when the three triples of any prescribed partition of $Y$ are added to the forbidden family.

| $k$ | Weights for intersections of size 0, 1, 2, 3 | Marked weight at most | Additional weight at most |
| ---: | --- | ---: | ---: |
| 0 | 1, 1, 1, 1 | 37 | 3 |
| 3 | 3, 2, 0, 0 | 82 | 6 |
| 1 | 0, 1, 0, 0 | 25 | 1 |
| 1 | 1, 0, 0, 0 | 31 | 2 |
| 3 | 0, 1, 2, 2 | 51 | 3 |
| 4 | 0, 0, 1, 1 | 29 | 2 |
| 4 | 2, 0, 3, 0 | 98 | 8 |

The extra weights follow by distributing the $k$ points of $S$ across the three excluded triples. To prove the marked-weight bounds, classify vertices into the five sets $\{z\},A,B,S,Y\setminus S$. For each row, the Lean certificate assigns integer prices to the fifteen possible unordered pairs of vertex types and a constant price to each color. For every matching meeting the seven-point hypothesis it checks that the priced matching covers the weighted marks of that color, after multiplying by the row denominator. Summing over colors charges every edge of K16 exactly once. Grouping still-unused partners by their types covers all matchings up to permutations within the five sets. [Lean prices and matching checks](NineOrdinary15.lean)

The forbidden family after the three exclusions has at most 40 triples. If it met every partition of $Y$, it would contain a minimal blocker from the nine-point catalogue, up to a relabeling. There are 89 entries of size at most 40. For each, Lean finds a row and a subset $S$ where the blocker's weight exceeds the sum of the last two columns. All triple weights are nonnegative, so containment is impossible. The matching and catalogue checks use Lean's native evaluator. The reduction of the coloring and the sum of the edge prices are the written argument above. [Nine-point catalogue and coverage proof](../endgame/) · [Lean exclusion check](NineOrdinary15.lean)

From the repository root, `./verification/replay.sh k15` checks the matching prices and the catalogue exclusions after rebuilding the nine-point catalogue.

## Two arbitrary exterior exclusions

Let $U,V$ be any two triples of the exterior nine points. Some completion clears all ordinary two-triple cuts and uses neither $U$ nor $V$. In particular, every prescribed split on an admissible seven-set has at least **three** completions. If there are exactly three, their exterior partitions have no triple in common pairwise. Two completions could be hit by choosing one triple from each. If two of three share a triple, that triple together with one from the third would hit all three.

To see the extra freedom, suppose adding $U,V$ to the ordinary marks hits every exterior partition. The ordinary family has at most 37 members, so the enlarged family contains a catalogue blocker of size at most 39. Relabel the exterior to put that blocker in catalogue form. For each nonnegative subset weight in the first table, the two exclusions can add at most twice its largest triple weight. Those tests eliminate most of the catalogue. Five additional rules price the nine points individually. [Lean prices and catalogue check](ExteriorWeights15.lean)

Each such rule puts a nonnegative integer weight on each of the 84 exterior triples and a signed integer price on each edge of the completed graph. Its edge prices have 57 entries. The first three price the root edges into the six, edges inside either starting triple, and edges between the starting triples. The next eighteen price the root edge and the six starting-point edges to each exterior vertex. The remaining 36 price the individual exterior edges. For each admissible matching, the sum of weights of its distinct ordinary marks is at most the sum of its eight edge prices. Summing over the fifteen colors uses each graph edge exactly once.

The matching check visits the nine individually labeled exterior vertices first. At each step it tries every remaining partner type, using one representative among the unused vertices of each starting triple. Permuting still-unused points inside that triple fixes every earlier edge and preserves the prices and exterior marks. To obtain the marks for a starting triple, take its three matching partners. A partner in the root or the opposite starting triple rules out this cut. Three exterior partners specify the mark outright. A single exterior partner can be combined with each exterior matching edge. Three matching edges wholly in the exterior give the complementary mark as well. The checker counts coincident marks once per color.

For each remaining blocker, one of the five rules gives it weight strictly greater than the sum of all graph-edge prices plus twice the largest exterior-triple weight. This contradicts containment after adding the two triples. Lean checks both the individual matching inequalities and the catalogue comparisons using its native evaluator. [Matching and exclusion theorems](ExteriorWeights15.lean)

## Protecting a prescribed color

Fix a color $c$ in addition to the two starting triples $A,B$. Suppose neither $z\cup A$ nor $z\cup B$ is closed in $c$, and that at most one edge of $c$ goes between $A$ and $B$. Then some completion clears **every ordinary two-triple cut in every color and every root cut in $c$**. In particular $c$ connects all five triples. This assertion allows the completion to depend on $c$.

To prove it, add the exterior triples closed with the root in $c$ to the ordinary marks. Seven nonnegative weight rules bound the resulting forbidden family. They use the five vertex groups above. For each rule the designated color receives one extra fixed price. The finite certificate tests the ordinary bill for every matching with at most two edges in the seven points, and the bill including root cuts whenever the designated matching satisfies the additional hypotheses. Summing the prices counts each edge once and the extra price once.

| Subset size | Weights for intersections of size 0, 1, 2, 3 | Total weight at most |
| ---: | --- | ---: |
| 0 | 1, 1, 1, 1 | 40 |
| 3 | 3, 2, 0, 0 | 89 |
| 1 | 0, 1, 0, 0 | 26 |
| 4 | 0, 0, 2, 3 | 62 |
| 1 | 1, 0, 0, 0 | 34 |
| 3 | 0, 1, 2, 0 | 56 |
| 4 | 1, 0, 2, 0 | 66 |

The first row gives at most 40 forbidden triples. Every one of the 89 minimal blockers through size 40 has a subset violating one of the seven rows, so an exterior partition survives. The arithmetic and catalogue exclusions use the Lean native evaluator. [Matching prices and blocker checks](ProtectedCuts15.lean)

For every specified color, **at least six of the ten splits on every admissible seven-point set** can protect that color. If its root mate is outside the seven points, both starting triples automatically pass the root test. At most two ordinary edges of the color lie in the seven. When there are two, exactly four splits separate both pairs across $A,B$. Choose one endpoint of each pair and one of the two remaining points for the first triple, then identify complementary choices. If the root mate is inside the seven, there is at most one other internal edge. At most one split puts its endpoints together with the root mate. All the other splits satisfy the test.
