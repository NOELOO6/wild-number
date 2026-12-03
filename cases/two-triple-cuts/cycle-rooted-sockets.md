# K51 with 851 through 925 distinct rooted triples

Every deletion of K52 whose prescribed root has 851–925 distinct forbidden triples admits seventeen winning triples on the remaining vertices. Combined with the previous [distinct-root socket bound](distinct-root-sockets.md) and the [fourteen-redraw bound](steiner-redraws.md), this proves the wild-number formula at any deletion with at most 925 distinct rooted triples.

Let m be the number of distinct rooted triples, n₃ the number with three labels, and D the number of duplicate ordinary six-set labels. The [nine-socket argument](hamiltonian-factorizations.md) requires the expected unordered shared-pair moment on connected frames to be strictly less than 150 times the mass of those frames. The one-color charge and the rooted-triple enumeration follow the previous bound. The price of two ordinary supports of size at least six can use the same n₃ as the price of rooted triples.

For a uniform unordered pair of colors let r indicate that its alternating cycle through the root is a square. Let k count its alternating six-cycles **outside the root cycle**. Direct counting gives

```
E[r] = (1275 − m + n₃) / 1275
D / 1275 ≤ E[k] ≤ 5D / 2550.
```

Indeed a double-labeled root triple contributes one rooted square, and a triple-labeled one contributes three. An ordinary six-set with t matching labels contributes t−1 duplicates and C(t,2) common six-cycles. Distinct perfect matchings on these six points form an alternating six-cycle, and the available 15 edges give t≤5.

The checker computes the directed/reverse exterior charge v for each of the 1,575 rooted cycle types. For any rational slope z, set uᵢ equal to the maximum of v−zk over types with r=i. Thus the exterior charge has mean at most (1−q)u₀+qu₁+z E[k], where q=E[r]. Add the rooted charge at the **same** m,n₃ before maximizing. At fixed m and z the sum is affine in n₃. The two endpoint multiplicities therefore suffice, independently of the sign of u₁−u₀. The checker tries slopes defined by pairs of priced cycle types and zero. For each, the worse endpoint of the bound on E[k] is used before taking the minimum.

For each 25-value m interval, split the possible D values into two or four contiguous intervals. The upper endpoint comes from the ordinary six-set incidence bound. Within each cell the forest verifier recursively covers every feasible integer X and D and obtains a nine-point connected-frame lower bound P₉. Both expected charges round upward and the connected-frame mass rounds downward. The strict inequality in every row is verified in Lean. The companion enumeration and rational matching bounds are replayed in Python and C++.

Run the following command from the repository root.

```bash
python3 cases/two-triple-cuts/forest/verify_cycle_socket_bands.py
```
