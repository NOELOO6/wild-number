# Counting cuts by the triples they leave outside

Every minimum proper coloring of K53 and K54 has wild number **36**. The proof at K53 fixes the root and two further vertices. It partitions the other 51 vertices into seventeen triples and finds an endpoint shared by every surviving ordinary cut. [Graph theorem](Exact53.lean) · [Weighted endpoint argument](../two-leaves/WeightedHost.lean)

For a fixed color, the smaller side of a cut contains some forced vertices and a choice of matching pairs. Each forbidden triple disjoint from the forced vertices meets at most three of the selectable pairs. If there are `P` pairs and the cut selects `b` of them, at least `choose(P−3,b)` selections leave that triple in the exterior. Summing over triples gives a lower bound on the number of forbidden triples outside the cuts. [Pair sampling](PairSample.lean) · [Sum over colors](ColorSample.lean)

A fourth-order Bonferroni bound estimates how many partitions of a region avoid its forbidden triples. An affine upper bound lets the exterior count use the preceding sum across cuts. A fifth-order Bonferroni lower bound counts full surviving layouts. The strict inequality for a common endpoint holds on 27 intervals covering all 817 possible counts of distinct forbidden triples, from 409 through 1,225. [Cut bounds](MeanPrices.lean) · [Endpoint inequality](MeanExact.lean)

Run `./verification/graph-bounds.sh leaf-orders` from the repository root. The K53 theorem uses Lean’s native evaluator for the closed integer interval check. Its axiom report includes `Lean.ofReduceBool`. The counting and graph reductions are checked by the ordinary kernel. [Replay script](../../../verification/graph-bounds.sh)
