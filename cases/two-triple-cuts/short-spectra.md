# Alternating cycles and the wild number of K52

Both conclusions concern an arbitrary one-factorization of K52. Count alternating cycles separately for each unordered pair of colors. Wild edges from a connected triple partition of a deletion give 34 wild edges on that K51 and its K52 completion.

* If the coloring has no alternating four-cycle, **every prescribed deletion has wild number 34**, with any number of alternating six-cycles. [Full four-band check](https://github.com/NOELOO6/wild-number/actions/runs/47153372298)
* If the total number of alternating four- and six-cycles is at most 250, **there is a deletion of wild number 34**, even if every vertex belongs to a four-cycle. [Full four-band check](https://github.com/NOELOO6/wild-number/actions/runs/47151198455)

## Choosing a root

Write Q for the global number of alternating four-cycles. Let q count the color pairs whose alternating component through the deleted vertex is a square. Such a pair closes a unique four-set through the root. Its two mate maps commute at that vertex. These equivalences, the pair count, and the following identities hold in Lean for the underlying coloring. [Root squares in an arbitrary coloring](RootSquareIncidence.lean)

Let m be the number of distinct rooted triples and t the number with three color labels. Summing over four-sets through the root gives q+m=1275+t and 3t≤q. Also m≤1275, since there are exactly 1275 labels. Summing q over all 52 vertices counts each alternating square four times. Hence some vertex satisfies 13q≤Q. If Q plus the global six-cycle count is at most 250, the resulting parameters satisfy

$$1256\le m\le1275,\qquad 1275-m\le q\le\min\{19,\lfloor3(1275-m)/2\rfloor\}.$$

Write D for the number of excess labels on ordinary closed six-sets. A six-set with t color labels contributes t−1 to D and a six-cycle for each pair of its labels. Thus D is at most the number of six-cycles away from the root and D≤250−13(1275−m). In the square-free case every root has m=1275. At most seven ordinary six-cycles can occur for one pair of colors, giving D≤8925.

## Two connected-frame counts

Let P₉ and P₆ be the probabilities of connected frames with hubs of nine or six vertices at the selected deletion. Write M for the expected shared-pair moment on connected nine-point frames, assigning zero to disconnected frames. If every subdivision fails, the blocker catalog gives both M≥150P₉ and 2M+3E[b]≥420P₉. Here E[b]=84(P₉−P₆) is the expected count of bad socket triples on connected frames. Consequently a complete obstruction would require

$$M\ge\max(150P_9,\;84P_9+126P_6).$$

The recurrence bounds the six- and nine-point terms on the same parameter interval of the same coloring. Each term uses its own counts of reserved vertices and its own long-component estimates. [Blocker inequalities](blocker-catalog.md) · [Counting the hub incidences](hub-selection.md)

For the 250-cycle theorem, classify each of the 1,575 rooted two-color types by the presence of a root square and by its total number k of squares and ordinary six-cycles. At each coarse interval the verifier finds a base price, a nonnegative charge for k, and a nonnegative additional charge for a root square that together dominate every type. Across all 1,275 pairs the sum of k is at most 250, and the number of pairs charged the root premium is at most q. The 152 certified intervals cover every permitted m, D and forest loss parameter X for the chosen deletion.

For the square-free theorem, keep all rooted types with no part of size two in their half-length partition. If k counts ordinary six-cycles, then D≤Σk≤5D/2. The upper inequality follows from t≤5 for the number of edge-disjoint perfect matchings on six vertices. For each rational slope z the maximum of (price−zk) over these types is a valid intercept. The verifier minimizes this bound after charging the appropriate endpoint for Σk. Its 80 intervals cover D from 0 through 8,925 and every feasible X.

The class proofs use exact matching counts and outward-rounded forest estimates. The release replay reconstructs the interval receipts using the stored rational coefficients and requires only a C++20 compiler and Python's standard library. Lean verifies the root selection and the final interval inequalities. The underlying hub argument was developed with joint_wild. [Replay](forest/verify_short_spectra.py) · [Lean checks](ShortSpectrumBounds.lean) · [Independent release replay](https://github.com/NOELOO6/wild-number/actions/runs/47154596249)

From the repository root, run either family or a single band.

```sh
python3 cases/two-triple-cuts/forest/verify_short_spectra.py squarefree
python3 cases/two-triple-cuts/forest/verify_short_spectra.py minimum --start 1256
```
