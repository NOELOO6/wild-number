# Choosing a K52 deletion by its alternating squares

Every minimum proper K52 coloring has wild number **34** if every vertex has at least **1,226 distinct rooted triples**. In particular, it suffices that every vertex belongs to at most 49 alternating squares. The graph may have any number of alternating six-cycles. The proof gives a K51 deletion of value 34. For a prescribed deletion, the proof uses its relation to the global square count.

Let Q be the number of alternating squares over unordered color pairs. Write q for those through a chosen vertex and m for its distinct rooted triples. If Q ≤ 250, the [square-budget theorem](square-budget-free-sixes.md) applies. Otherwise choose a vertex of maximum q. Since each square has four vertices and the graph has 52 vertices,

$$ Q\le 13q,\qquad 1275-m\le q\le\lfloor 3(1275-m)/2\rfloor. $$

This puts m at most 1,261. The previous high-density proof covers 1,251–1,261 at this same vertex because it uses the minimum-density choice only to obtain the displayed upper bound on Q. For 1,226–1,250 the following separate calculation proves 34 at **any prescribed vertex** satisfying $Q\le13\lfloor 3(1275-m)/2\rfloor$. Hence it also applies when all vertices have m ≥ 1,226 by choosing the maximum-square vertex. [Graph-level selection and interval checks](ChosenSquareRoot.lean) · [Earlier high-density argument](square-budget-free-sixes.md)

## The rational bound

Separate the 1,575 rooted two-color spectra by three numbers. These are the indicator that the chosen vertex lies on a square, the total number of squares of the two colors, and the number of their six-cycles avoiding the chosen vertex. For each spectrum subtract a signed price for the first and last count, and a nonnegative price for the middle count. Bound what remains by the maximum over all spectra. When adding back the prices, use the known upper bound on Q, the local q, and the upper or lower bound on ordinary six-cycles according to the sign of the price. The six-set inequality $6C+5D+H\le2X$ bounds the upper endpoint. For the contribution of rooted triples with shared edges, sum the separate prices for triples bearing one, two or three labels. [Grouped frame calculation](grouped-socket-regions.md) · [Six-set inequality](SixSetSpoilage.lean)

The search produced 62 rectangles in four duplicate-count ranges. For 26, the price of the global square bound can be omitted. The other 36 use it. The independent replay reads the stored rational prices, recomputes the upper bounds by enumerating every admissible local multiplicity, and regenerates a strictly greater connected-frame mass for every rectangle. The smallest strict margin is 258,580 on the integer scale of one trillion. Lean checks coverage and the strict inequalities. The transfer and forest recurrences run in Python and C++. The frame and region arguments build on joint_wild’s work. [Discovery run](https://github.com/NOELOO6/wild-number/actions/runs/47159067386) · [Independent exact replay](https://github.com/NOELOO6/wild-number/actions/runs/47193019112)

Run `python3 cases/two-triple-cuts/forest/verify_chosen_root.py 1226` from the repository root to replay this band. For an unresolved K52 coloring, a vertex maximizing q must have m between 1,051 and 1,225, and Q must be between 251 and 4,368. These are necessary conditions for a counterexample.
