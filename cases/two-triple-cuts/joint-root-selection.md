# Selecting one of the 52 deletions using the full short-cycle spectrum

Consider a proper 51-coloring of K52. Each color pair decomposes the vertices into alternating cycles. Write their half-lengths, including repetitions, as a partition P of 26 into integers at least 2. A part j repeated n times contains exactly 2jn of the 52 possible roots. This gives 478 unmarked spectra and 1,575 marked spectra.

## Local parameters shared across all roots

Let Q and G count all alternating squares and six-cycles over unordered color pairs. Let E and L count the excess matching labels on globally closed four- and six-sets, respectively. A support closed by t colors carries excess t−1 and contributes binom(t,2) alternating cycles. At a root r write e=1,275−m for its incident four-set excess, q for its incident squares, D for the ordinary six-set excess and C for the ordinary six-cycles. An ordinary support avoids r. Therefore the means of e,q,D,C over the vertices are E/13, Q/13, 23L/26, 23G/26. For one root, L−D ≤ G−C ≤ 5(L−D)/2 and q+G−C ≤ 1,275. Each color pair covers 52 vertices and gives 2Q+3G ≤ 26·1,275 after summing supports. In particular a single global L allows local D in a window of at most 1,275.

For exact joint costs, decorate each alternating square by its four-set multiplicity t in {2,3} and each alternating six-cycle by its six-set multiplicity t in {2,3,4,5}. On each support assign 2/t excess to each unordered pair of its closing colors. The assigned amounts sum to t−1. A marked square contributes 2/t to e and 1 to q. Each ordinary six contributes 2/t to D and 1 to C. All four parameters consequently decompose as sums of contributions of individual color pairs. Within an unmarked spectrum only the number of triply labeled squares and the histogram of the four six-set labels matter. This gives 9,648 decorated spectra. They include every possible actual coloring.

The rooted and mixed part of the pair-moment upper bound is affine in e and q. If p is the net price per intrinsic pair and v₁,v₂,v₃ are the three mixed prices, its contribution is

    (3825−9e+3q)p + (1275−3e+q)v₁ + (3e−2q)v₂ + (q−e)v₃.

Indeed there are q−e triply labeled rooted triples, 3e−2q doubly labeled ones, and 1,275−3e+q singletons. This separates joint rooted prices without relaxing either statistic.

## One root across changing local probability bounds

Let b be a box of local parameters, and for a marked spectrum k of a pair put Z_b(k) equal to a rational upper bound on its signed contribution. Normalize so the mean over 1,275 pairs bounds the moment upper bound minus the certified mass available to beat it. The box may include its same-color charge as a constant. For any rational vector a, its signed deficit stays upper-bounded after adding a·s−min₍b₎a·s, where s=(e,q,D,C). Distribute this term using the decorated contributions above. Each of the 52 roots may lie in a different admissible box.

Choose one positive rational scale t_b per box. For each unmarked decorated type P take the weighted sum over its possible marked cycles of the largest t_b Z_b for that mark, with weights equal to the actual root frequencies. If every such mean is strictly negative, some deletion has negative deficit and admits a winning layout. To see this, choose the actual box at each root and sum the resulting bounds over the 52 roots. Interchange the roots and color pairs. Each actual pair obeys its own spectrum bound. If all 52 deficits were nonnegative, multiplying by t_b would preserve that sign and contradict the strict bound. A global linear bound in Q,E,G,L can be used in place of requiring a negative maximum over unrelated spectra.

A stronger test assigns root boxes common counts n_b summing to 52. For each spectrum P choose rational offsets h_b(P). Replace the mean bound for P by

    [sum_b n_b h_b(P) + sum_k frequency(P,k) max_b(t_b Z_b(k)−h_b(P))]/52.

The offset is charged exactly once for each root and pair. For two boxes the optimal value is explicit. Start with all roots in box two. Sort the 52 differences t₁Z₁−t₂Z₂ and assign the n₁ largest to box one. A threshold between the corresponding two consecutive differences supplies an exact dual certificate. The same n_b must be used across types. This procedure still allows a different allocation of which roots occupy each box for each pair, which gives an upper bound.

The rooted spectrum calculation, the two-box optimization, and the decorated incidence identities are implemented in [the rational selector](forest/root_selection.py). The [independent graph test](forest/check_root_selection.py) enumerates all four- and six-set multiplicities and all marked cycles in two proper K52 colorings and compares their local statistics at all 104 roots. It also checks every decorated frequency sum. [Lean selection and six-set incidence](JointRootSelection.lean) proves the signed sum test, the common-box offset bound, positivity of rescaling and the 46-fold incidence. These lemmas are a reduction for a future full parameter cover.
