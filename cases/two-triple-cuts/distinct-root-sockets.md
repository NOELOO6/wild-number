# K51 with 776 through 850 distinct rooted triples

Every prescribed deletion with 776–850 distinct rooted triples satisfies the wild-number conjecture. The region includes all two-color cycle types and all feasible counts of repeated six-sets. The connected nine-point frame argument gives a partition into seventeen winning triples.

Write H for the family of distinct triples that are closed for at least one matching at the fixed deletion. A triple in H contains the root mate and an ordinary edge of each of its labels. As in the [socket moment argument](hamiltonian-factorizations.md), let M₂ count unordered pairs of bad socket triples sharing a pair. Every wholly blocked connected nine-point frame has M₂ at least 150. The following three charges upper-bound the unconditional mean of M₂ on connected frames.

* Two members of H can be counted directly. For an ordinary pair, its three candidate completions are the root mate of its edge color and the two mates obtained by using either point's root color. The candidates coincide in exactly the groups of intrinsic labels of the resulting triples.

More explicitly, a doubled candidate for an ordinary pair belonging to a double-labeled triple occurs for all three of its pairs. On each pair the labels specify two of the three candidate roles, hence exactly two completions. A triple with three labels supplies all three roles on each of its three pairs. Consequently the pair histogram at one, two and three distinct completions is respectively 3n₃, 3n₂ and 1275−3n₃−3n₂, where nᵢ is the number of i-labeled triples. Its pair count is 3825−6n₂−9n₃. All four vertices must enter the nine sockets, with probability C(9,4)/C(51,4). The residual 47 points must avoid rooted and two-block ordinary obstructions with five reserved sockets.

* For one member R of H and an exterior cut of another socket triple, first fix the two shared points and the third point of R. Among the 51 colors, exactly f are intrinsic to R. On the four points consisting of the root and R, each intrinsic color consumes two opposite edges. Among the other colors there are 6−2f singles with a prescribed edge and 45+f without an edge in the four points. A cut on b ordinary points contains both shared vertices and omits the third. It contains the root just when b is odd. Its visible four-point pattern either disagrees with this membership or fixes a certain number of selected and omitted matching edges. Choose the remaining edges by a binomial coefficient. The repeated shared vertices and the unique remaining point of R give d-shore cells of sizes (2,b−2) and (1,50−b), with reserved sockets (2,1) and (1,5). In each shore use the typed matching attachment and the product of the two regional avoidance bounds, taking the smaller. The root mate's cell and number of nonroot edges crossing the cells are both determined by the visible pattern. The attachment uses the merged hub piece within each shore. Thus the price includes the other color connecting before refinement. If the second color is intrinsic, the same-color charge below already applies. Multiplying these prices by n₁,n₂,n₃ and adding the previous charge is affine in n₃ at fixed m, with n₂=1275−m−2n₃. The checker uses both ends of the feasible interval.

* For two exterior cuts with different colors use the directed/reverse four-cell intersection price and require both ordinary supports to have at least six points. Check all 1,575 rooted alternating-cycle types. For witnesses of the same color use the one-color attachment recurrence on cells with socket counts (2,1,1,5). These last two terms also cover frames charged more than once by other terms.

The proof uses the [induced-region forest sieve](forest-sieve.md) to lower-bound the probability P₉ of a connected nine-point frame. The rational quadratic weights are checked with three distinguished triples and fourteen ordinary triples. All bounds round outwards. The checked root interval is compared against the upper charges by 150P₉. The Lean file verifies the receipt and the pair-histogram arithmetic. The matching enumeration and forest bounds are replayed separately.

Run these commands from the repository root.

```bash
python3 cases/two-triple-cuts/check_distinct_socket_pairs.py
python3 cases/two-triple-cuts/forest/verify_distinct_sockets.py
```

The first command independently counts the marked support choices on small factorizations and checks the histogram and local edge types on orders 10, 16 and 52. The second requires a C++20 compiler and Python's standard library.
