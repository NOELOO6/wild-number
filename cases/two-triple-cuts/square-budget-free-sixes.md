# K52 with few alternating squares or high rooted-triple counts

In a minimum proper coloring of K52, count each alternating four-cycle once for its pair of matching colors. At a vertex r let m(r) be the number of distinct three-vertex sets left by deleting r from the matching-closed four-sets through r. The wild number is **34** in either of these cases.

* The total number of alternating four-cycles is at most **250**. Six-cycles are unrestricted.
* Every vertex has **at least 1,251 distinct rooted triples**. In particular it suffices that each vertex belongs to at most 24 alternating squares.

The first condition controls the global square count. In the second, if that count exceeds 250, the proof obtains a working deletion at a vertex minimizing m. A working deletion suffices for K52, and the general lower bound gives equality. Both conclusions use the six- and nine-point frame counts developed with joint_wild. [Previous frame bounds](short-spectra.md) · [Exact square-budget check](https://github.com/NOELOO6/wild-number/actions/runs/47154950931)

## Choosing the marked vertex

Write Q for the global square count and q for the number through the marked vertex. At any vertex, if e = 1,275−m, then e≤q≤⌊3e/2⌋. The count over all vertices is 4Q. If Q≤250, choose a vertex minimizing q. It satisfies q≤19 and 1,256≤m≤1,275. Each pair of colors has at most seven ordinary alternating six-cycles unless its root cycle is a square, when eight are possible. Thus the ordinary six-set duplicate count satisfies D≤7·1,275+q.

If all vertices have m≥1,251, choose one minimizing m. The square counts at all vertices are at most ⌊3(1,275−m)/2⌋. Consequently Q≤13⌊3(1,275−m)/2⌋. If m≥1,262 this is at most 247, already covered by the first result. For the remaining densities the three checked intervals start at 1,251, 1,256 and 1,261. In each interval use the upper bound on Q at its least m. [Graph-level root selection](RootSquareIncidence.lean) · [Kernel check of both covers](SquareBudgetTables.lean)

## Keeping ordinary six-cycles in the price

For each of the 1,575 two-color types the directed transfer bounds its contribution to the expected number of pairs of bad triples sharing an edge. Write s for all squares in that type, k for ordinary six-cycles, and r for the indicator that the root cycle has length four. For each proposed nonnegative price a per square and signed price b per ordinary six-cycle, subtract as+bk from each type price. Take the maximum separately at r=0 and r=1. Average the two maxima using the allowed interval for q/1,275. Put back aQ/1,275 with the certified upper bound on Q, and b times the appropriate endpoint for the average number of ordinary six-cycles. Minimizing over the proposed prices preserves an upper bound. The one-color charge is added separately.

If C is the total number of ordinary alternating six-cycles, D≤C≤5D/2 by the six-set multiplicity bound. In the 1,251–1,255 interval the additional constraint is

$$6C+5D+(114m-22\cdot1275)\le2X,$$

where X is the total loss of clean subdivisions. For a matching-closed ordinary six-set with t closing colors and a distinct intrinsic triples, the closing colors occupy 3t of its 15 internal edges. Each triple uses one of the remaining edges. An edge determines at most one intrinsic triple, so a+3t≤15. If u of its ten divisions are spoiled, a≤2u. Checking t=1 through 5 gives 6·C(t,2)+5(t−1)+ta≤2(10(t−1)+u). Summing gives the displayed inequality. The total of ta is 114m−22·1,275. A rooted triple with f labels has 45+f transversal closing colors with a unique six-set each and 3−f closing colors using an internal edge, with 23 six-sets each. [Graph-level six-set inequality](SixSetSpoilage.lean) · [Uniform finite-sum inequality](SixSetCycles.lean) · [Exact graph incidence and stronger regional bounds](six-set-incidences.md)

The four square-budget ranges contain 444 rectangles. The three minimum-density ranges contain 331. Each proof encloses all feasible D and X, with exact rational upper bounds on the moment and a strictly larger lower bound from the two connected-frame masses. The source recurrence is checked by the Python/C++ verifier. Lean checks the graph-level incidences and the complete interval receipts. [Minimum-density checks](https://github.com/NOELOO6/wild-number/actions/runs/47155588514) · [1,251–1,255 shards](https://github.com/NOELOO6/wild-number/actions/runs/47157783244) · [Independent packaged replay](https://github.com/NOELOO6/wild-number/actions/runs/47162565609)

To replay one interval, run `python3 cases/two-triple-cuts/forest/verify_square_count.py square 1256` or `python3 cases/two-triple-cuts/forest/verify_square_count.py density 1251` from the repository root.

The [chosen-root proof](chosen-root.md) extends the minimum-density threshold to 1,226.
