# Repairing one disconnected color by exchanging vertices

At K51, every minimum proper coloring either has wild number 34 or admits a 34-edge layout and a color for which **at least 248 ordinary vertex swaps repair that color**. Every failed attempt among these swaps must spoil a previously connected color. The other color can fail only across a cut that originally had exactly two crossing matching edges. This gives a necessary condition for any counterexample without a symmetry assumption. [Existence of the starting layout](near-long.md)

## Exactly which swaps spoil a connected color?

Contract each triple to one block and keep the prescribed root as a singleton. For one color retain its matching edges on these blocks, including loops and parallel edges. Let $b$ count bridges of this multigraph when it is connected. Let $p$ count unordered pairs of distinct nonbridge edges whose simultaneous removal disconnects it. **Exactly $(b-1)^2+2p$ ordinary vertex swaps disconnect this color.** Each swap exchanges two vertices in different blocks. The formula also applies to other block sizes whenever the prescribed root is a singleton with one matching edge.

To see which cuts can close, fix an old union of blocks $S$ and exchange $x\in S$ with $y\notin S$. Write $f$ for the matching partner. If the new cut closes, the old matching had exactly two edges leaving $S$. For inside ends $u,v$ the only swaps that close it are $(u,f(v))$ and $(v,f(u))$. Conversely both work. A cut with both exchanged vertices on the same side is unchanged. Lean proves the equivalence for every finite set under a fixed-point-free involution. [Kernel proof of the cut criterion](SwapBoundary.lean)

In a connected multigraph, two nonbridge edges form a cut together precisely when removing both leaves two components. Both edges then cross the partition, which is unique up to complement. Removing two bridges leaves three components on a path. The middle component determines the unique cut crossed by both and by nothing else. A bridge and a nonbridge cannot form such a cut, since the nonbridge lies on a cycle and that cycle could cross just once. This accounts for two spoiling swaps for each bridge pair and each pair counted by $p$. A swap of endpoints on a single matching edge keeps the matching unchanged. Every other swap identifies its unique pair of matching edges, so different pairs contribute different swaps.

The root edge is a bridge. Among each of its $b-1$ pairings with another bridge, one of the two spoiling swaps uses the root. Excluding these leaves $2\binom b2-(b-1)+2p=(b-1)^2+2p$. If moving the singleton is allowed, exactly $b-1$ swaps involving it spoil the color.

## Exactly which swaps join two components?

Suppose the failed color has two components. Let $v_A,v_B$ be their ordinary vertex counts. Let $e_A,e_B$ count ordinary endpoints of matching edges that are bridges in their respective components. **Exactly $v_Av_B-e_Ae_B$ ordinary swaps repair the color.**

Such a swap must cross between the components. It removes the two selected matching edges on the contracted graph and reconnects their ends crosswise. If neither edge was a bridge, each old component stays internally connected. If precisely one was a bridge, both of its pieces connect to the other component. If both were bridges, removing them gives four pieces and two new edges cannot connect all four. This proves the count, including loops.

At K51 the previous forest sieve gives a layout with at most one failed color. When there is a failure, it has exactly two components containing $a,b\ge3$ ordinary triples, with $a+b=17$. Let the root be on side $A$. A connected graph on $k$ vertices has at most $k-1$ bridges. Thus side $A$ has at most $a$ bridges and at most $2a-1$ ordinary bridge endpoints, since the root edge itself is a bridge. Side $B$ has at most $b-1$ bridges and at most $2b-2$ such endpoints. The number of repairs is at least
$$9ab-(2a-1)(2b-2)\ \ge\ 248.$$
More generally, when both components contain at least three triples and there are $t=a+b$ triples in total, this bound is at least $17t-41$. Substituting $a=3+u$ and $b=3+v$ leaves the nonnegative difference $2u+5uv$. Lean proves the inequality for all such orders. [Numerical lemma](SwapBoundary.lean)

Consequently, if every repair fails, the other fifty colors satisfy
$$\sum_{d\ne c} \big((b_d-1)^2+2p_d\big)\ \ge\ v_Av_B-e_Ae_B\ \ge\ 248.$$
For any given layout the left side is an upper bound on the number of repairs those colors can collectively spoil. The difference, when positive, is a lower bound on the number of simultaneous repairs. For example, one cyclic K51 palette and layout give 590 swaps repairing the failed color, while the other colors can spoil at most 568 swaps between them. The example therefore has at least 22 simultaneous repairs. The independent checker also compares the formulas to every ordinary vertex swap in three marked layouts at K15, K27 and K51. [Reproducible checks](swap_repair.py)

For the even successor K52 the singleton may instead be exchanged with an ordinary vertex on side $B$. Such a move repairs the failed color exactly when the matching edge at that vertex is a nonbridge. There are at least $3b-(2b-2)=b+2$ choices. The sum of $b_d-1$ over the other colors bounds the number of these moves they can collectively spoil. Both unrestricted orders remain open. A count over all pairings selects a common layout with at least 338 ordinary repairs and at least 372 when the singleton can move. [Distribution of repairs](repair-distribution.md)
