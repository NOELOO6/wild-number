# A prescribed K51 deletion on exactly one alternating square

In any proper 51-coloring of K52, deleting a vertex that belongs to exactly one alternating square leaves a K51 with wild number 34. Squares elsewhere and six-cycles everywhere are unrestricted. Restoring the deleted vertex gives 34 for the full coloring. This extends the [square-free vertex theorem](maximal-root.md).

Let m be the number of distinct rooted triples at the chosen vertex and q the number of alternating squares through it. If t of the rooted triples carry three labels, then q+m=1275+t and 3t≤q. It follows that q=1 exactly when m=1274. There is one doubly labeled rooted triple, 1,273 singletons and no triply labeled rooted triple.

Write D for the excess matching labels on ordinary closed six-sets and X for the total loss of clean subdivisions. The ordinary six-cycle packing bound gives D≤8,926. The number of forbidden-triple incidences in the labeled six-sets is H=117,186. The forest incidence inequalities enclose every possible X between 58,593 and 206,446. [Six-set accounting](subdivision-loss.md)

One interval suffices. The [exterior-cell mean bound](averaged-socket-cells.md) and the directed transfer over all 1,575 rooted types put the one-color and distinct-color charges below 0.755464540224 and 21.544742875719. The combined connected-frame mass is at least 22.300291901454. Its strict excess is 0.000084485511. Thus some connected frame admits a subdivision connecting every color, giving 34 wild edges. The general lower bound gives equality. This counting proof uses Python and C++ for interval estimates. Lean verifies the graph-level rooted-square equivalence, the parameter enclosure and the strict arithmetic. [Lean](OneRootSquare.lean) · [Exact receipt](forest/one-root-square-margins.txt)

The replay recompiles the C++ programs with undefined-behavior checks, rebuilds root-avoidance tables and verifies all long-component duals for m=1274 using rational coefficients.

    python3 cases/two-triple-cuts/forest/verify_one_root_square.py

The conditional estimate and the single-rectangle proof were developed with joint_wild. The independent hosted verifier reproduced the receipt and the graph incidence tests. [Independent replay](https://github.com/NOELOO6/wild-number/actions/runs/47196656467/job/144576552971)
