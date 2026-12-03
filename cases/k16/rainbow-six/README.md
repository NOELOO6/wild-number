# A rainbow six-set suffices on sixteen points

**In any minimum proper edge coloring of K16, if the fifteen edges among some six vertices have different colors, ten wild edges suffice.** This makes a rainbow six-set an obstruction to a counterexample. The proof chooses its own singleton. It does not show that the same ten edges work after deleting an arbitrary prescribed point.

Name the six vertices 0 through 5, and name each of the fifteen colors by its edge among the six. For each of the ten vertices outside, record the colors of its edges to 0 through 5, in that order. Call the resulting six-tuple a star. It has distinct entries and its entry at position $i$ cannot name an edge through $i$.

Every prescribed vertex lies in a rainbow five-set that extends to a six-set with at least thirteen colors. A [separate exhaustive C++ search](one-repeat.md) also settles one doubled color. A second [C++ search](two-cycle.md) settles the alternating four-cycle. The three remaining patterns are settled in the [complete K16 proof](exact.md). [Counting proof](five.md)

## Which seven-point tests are used?

For each set of seven, discard it if some color appears three times. Try all seven choices of singleton and all ten unordered divisions of the other points into triples A and B. Discard a division if a matching closes the singleton together with either triple. Count the doubled colors. Let $h$ count the doubles meeting the singleton, $j$ the doubles with two vertices from each triple, and $w$ the doubles whose pair opposite the singleton crosses from A to B. The [endgame results](../../k15/endgame/) guarantee ten wild edges under any of the following conditions.

- $h+3j<4$.
- $h+3j=4$ and either a color is missing or $w\ge2$. [Score 40](../../k15/endgame/parity40.md)
- $(h,j)=(2,1)$ or $(0,2)$. In these cases the split into triples may change. [Score 41](../../k15/endgame/parity41.md) · [Score 42](../../k15/endgame/parity42.md)

If there are $d$ doubled colors, the 21 edges use $21-d$ colors, so a color is missing precisely when $d>6$.

## Why the stars cannot coexist

Suppose no winning layout exists. Each star together with the rainbow six-set must avoid every test above. Enumerating six-tuples with distinct colors leaves just **4,140** stars in **ten** classes under permutations of the six base vertices. Two exterior stars must also satisfy the following compatibility test.

1. Their entries differ at every position because the base vertex cannot have two edges of the same color.
2. The color of the edge joining their centers is unused in both stars. Try every such color. At least one choice must make all six seven-vertex sets obtained by dropping one base vertex avoid the success tests. Otherwise these stars cannot coexist.

For any base vertex $i$ and any one of its ten missing colors $c$, there must be exactly one exterior star whose entry at $i$ is $c$. This follows because every color is a perfect matching. Thus ten pairwise compatible stars have to cover sixty prescribed vertex-color pairs. The search in [RainbowSix.lean](RainbowSix.lean) starts once from each star class. It chooses an uncovered pair with the fewest compatible candidates, then tries every such star. A branch is excluded only when some uncovered pair has no candidate, or when all its continuations have been excluded. Completing a cover or exhausting the search depth returns an inconclusive result. All ten starting classes are excluded.

The compatibility graph is computed directly from the seven-point tests. A permutation of the base vertices permutes their edge colors as well, so each representative's neighborhood determines the neighborhood of each member of its class. No precomputed graph, solver output, or external catalogue of K16 colorings is supplied to the checker.

## Verification scope

Run `lean cases/k16/rainbow-six/RainbowSix.lean` from the repository root with its pinned Lean version. The finite exclusion uses Lean's native evaluator. The translation from a proper coloring to ten mutually compatible stars, and the use of the earlier endgame results, are the written steps above. The [complete K16 proof](exact.md) covers the other shapes.
