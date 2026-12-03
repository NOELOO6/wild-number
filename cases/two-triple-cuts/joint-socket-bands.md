# K51 through 975 rooted triples

Every deletion with at most 975 distinct rooted triples admits a partition into seventeen triples that connects all 51 colors. The new range is 926–975. It follows the earlier [two-color cycle bound](cycle-rooted-sockets.md). For each proof the root is prescribed. Replacing the deleted vertex gives the corresponding K52 conclusion.

Let P₉ and P₆ be the probabilities of a connected nine- or six-point frame. Let B and M₂ count bad socket triples and unordered pairs of bad triples sharing two vertices on a connected nine-point frame, and take both counts to be zero elsewhere. Count refinements from a nine-point hub that leave a six-point hub. This gives E[B] = 84(P₉−P₆). If every connected nine-point frame is blocked, the [finite blocker census](blocker-catalog.md) gives both M₂ ≥ 150 and 2M₂+3B ≥ 420 on every such frame. It follows that

```
E[M₂] ≥ max(150 P₉, 84 P₉ + 126 P₆).
```

The forest verifier bounds both probabilities directly. The six-point calculation leaves fifteen ordinary triples and the nine-point calculation leaves fourteen. Both use their own root-avoidance tables and prices for larger components in both orientations. At each admissible parameter box the checker may use either lower bound on the displayed maximum. A strict crossing of the upper estimate of E[M₂] proves the existence of a winning refinement.

## A repeated charge on six-point shores

The [distinct-root enumeration](distinct-root-sockets.md) already pays for every pair of bad triples that are both members of H. Its mixed charge pays again when the second triple belongs to H and also has a matching-closed exterior shore. Part of this extra charge can be removed explicitly.

Write an ordered pair of distinct H triples sharing a pair as R={u,v,y} and T={u,v,z}. At most ten colors have an edge within the five points consisting of the root, u,v,y,z. For each of at least 41 remaining colors all five matching edges through these points are different. The three edges through u,v,z produce an ordinary six-point shore. It contains u,v,z and omits y and the root. On its four points outside u,v any one socket choice was counted in the original mixed price. Choosing z produces T, already paid by the two-rooted charge.

If the two-cell left price is L after upwards rounding on scale s, each individually excluded choice removes at least max(0,L−3s). For k different excluded choices in the same four-point cell, at most (4−k)s remains. As L ≤ 4s, the reduction by k times max(0,L−3s) is valid for each k. The outside price is independent of the choice. There are two orientations of each unordered pair of rooted triples, so the removed charge is at least 82 times the resulting single-choice reduction per pair. All computations use the same enclosing prices before and after this subtraction.

## Transfer and replay

The joint bound on the remaining rooted and exterior charges retains the rooted-square and ordinary-six counts from the [previous interval proof](cycle-rooted-sockets.md). The directed transfer first rounds the two shore factors upward on scale 10⁹. Each resulting signature contributes to an alternating-cycle type with an explicitly counted nonnegative multiplicity. For reuse across many parameter boxes the checker rounds the normalized contribution of each signature and row upward on scale 10¹⁵ before applying the cycle-type count. It then takes the smaller of the two directional bounds in each row, and the maximum within each of the two-color classes. Rounding before the sum preserves the upper bound. All 1,575 rooted cycle types are included. A slow independent recomputation is available for the first box.

The table lists rectangular bounds on m, duplicate count D, and subdivision loss X. The companion checks both their numerical margins and the union of the rectangles. On each slab in D the smallest required X lower bound occurs at the first D and the largest required X upper bound at the last D. This reduces the cover test to a union of integer intervals. Lean checks that the rectangular cover has no gap, verifies every numerical margin and proves the arithmetic implication of the two blocker inequalities.

```bash
python3 cases/two-triple-cuts/forest/verify_joint_socket_bands.py --cross-check
```

The bound covers arbitrary proper redraws of 22 Steiner colors, since each redrawn color adds at most 25 rooted triples to the original 425. The 16 new rectangles were independently replayed with all rooted two-color classes, including the cross-check against direct enumeration. This computation was developed with joint_wild. [Hosted certificate](https://github.com/NOELOO6/wild-number/actions/runs/47155406841/job/144427946997) · [851–925 replay](https://github.com/NOELOO6/wild-number/actions/runs/47154596249)
