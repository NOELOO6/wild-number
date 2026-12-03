# Allowing alternating squares at K51 and K52

Consider a one-factorization of K52 and a specified vertex r. Suppose that no alternating four-cycle of two colors contains r, every alternating six-cycle of two colors contains r, and there are at most **113 alternating four-cycles in total**, counted over unordered color pairs. Then deleting r gives wild number **34**, and the full coloring also has wild number 34. The same argument sometimes allows up to 2,241 squares, depending on the forest parameter X. [Forest parameters](forest-sieve.md) · [Nine-point moment test](blocker-catalog.md)

In particular, any K52 coloring with no alternating six-cycles and at most twelve alternating four-cycles has wild number 34. At most 48 vertices belong to its squares, so at least four vertices give winning deletions. More generally, with q ≤ 12 squares there are at least 52−4q such deletions.

To see the quantitative improvement, work in a fixed parameter interval of the [square-free certificate](square-free-cycles.md). There are 1,275 unordered color pairs. For a pair whose union contains k squares the root component has half-length at least three, and no other component has half-length three. There are 221 possible types with k=0. For k from 1 through 11 their respective counts are 148, 97, 63, 40, 25, 15, 9, 5, 3, 1 and 1. Allowing ordinary squares does not change either the 1,275 distinct rooted triples or the uniqueness of a color on a closed ordinary six-set. The same lower bound on connected frames and upper bound on same-color witnesses apply.

Write p, s and d for the existing lower bound on connected frames, the same-color price and the different-color price when every pair is square-free. The stored prices include the multiplier 1,275. For k ≥ 1, let cₖ be the largest price among all rooted types with k squares, computed with the same multiplier. Compute cₖ on the first interval and enclose the remaining sixteen intervals together. A valid price for the total different-color contribution is

$$d+\frac{Q}{1275}\max_{1\le k\le11}\frac{c_k-d}{k},$$

where Q is the number of alternating squares. In all seventeen intervals the sum of this bound and s is strictly below 150p at Q=113. The [blocker threshold](blocker-catalog.md) ensures a winning partition into seventeen triples. This estimate prices each of the 407 additional cycle types, including types with more than one square.

The Python replay recomputes both sets of eleven prices and compares them directly to the Lean literals. Lean checks all 187 interval and type-count inequalities and the sum over the palette. The alternating-cycle counts and forest enclosures use the exact rational and outward-rounded checkers of the original family theorem. [Recompute the bounds](forest/verify_square_budget.py) · [Lean arithmetic and aggregation](SquareBudget.lean)
