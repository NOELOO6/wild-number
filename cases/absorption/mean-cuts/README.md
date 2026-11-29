# Counting cuts by the triples they leave outside

Every minimum proper coloring of K53 and K54 has wild number **36**. The proof at K53 fixes the root and two further vertices. It partitions the other 51 vertices into seventeen triples and finds an endpoint shared by every surviving ordinary cut. [Graph theorem](Exact53.lean) · [Weighted endpoint argument](../two-leaves/WeightedHost.lean)

For a fixed color, the smaller side of a cut contains some forced vertices and a choice of matching pairs. Each forbidden triple disjoint from the forced vertices meets at most three of the selectable pairs. If there are `P` pairs and the cut selects `b` of them, at least `choose(P−3,b)` selections leave that triple in the exterior. Summing over triples gives a lower bound on the number of forbidden triples outside the cuts. [Pair sampling](PairSample.lean) · [Sum over colors](ColorSample.lean)

A fourth-order Bonferroni bound estimates how many partitions of a region avoid its forbidden triples. An affine upper bound lets the exterior count use the preceding sum across cuts. A fifth-order Bonferroni lower bound counts full surviving layouts. The strict inequality for a common endpoint holds on 27 intervals covering all 817 possible counts of distinct forbidden triples, from 409 through 1,225. [Cut bounds](MeanPrices.lean) · [Endpoint inequality](MeanExact.lean)

Run `./verification/graph-bounds.sh leaf-orders` from the repository root. The K53 theorem uses Lean’s native evaluator for the closed integer interval check. Its axiom report includes `Lean.ofReduceBool`. The counting and graph reductions are checked by the ordinary kernel. [Replay script](../../../verification/graph-bounds.sh)

## One prescribed vertex at K61

Every minimum proper coloring of K61 and K62 has wild number **41**. At K61, fix any attachment vertex distinct from the root and partition the remaining sixty vertices into twenty triples. A cut that excludes the prescribed vertex incurs an extra charge if every triple on its inside closes with that vertex in some color. [End-to-end theorem](Exact61.lean) · [Endpoint criterion](../single-leaf/SingleHost.lean)

For an inside triple marked by color `c`, the mate of the prescribed vertex belongs to the triple. No six-set containing the triple and avoiding the prescribed vertex can close in that color. Exactly three colors have an internal edge of the triple, and `c` is one of them. Removing its contribution leaves at most 116 neighboring triples at K61. Counting the two marked blocks of a six-set gives the revised charge. [Marked six-set bound](MarkedNeighbors.lean)

After three forbidden triples have been chosen in the fourth-moment calculation, the fourth must lie in the remaining region. Its upper bound uses both the thinned family size and the number of forbidden triples that fit there. The final strict inequality holds on 51 consecutive intervals covering all counts from 580 to 1,740. The public replay checks the interval arithmetic with Lean’s native evaluator. [Regional bound](RegionalCuts.lean) · [Counting inequality](SingleMean.lean)
