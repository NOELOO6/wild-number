# Fifty repairs with at most four other failures on K51

Choose any color in a minimum proper coloring of K51. There is a partition into seventeen triples such that the chosen color has two components, on eight and nine triples, **at most four other colors are disconnected**, and **at least fifty distinct exchanges** connect the chosen color while preserving every previously connected color. Each of those exchanges creates no new union of blocks closed under another matching. These statements hold on the same starting layout.

One can also prescribe ten other colors that must all be connected at the start. There is a layout meeting that condition with at least 49 exchanges. This is a separate choice of starting layout. With no condition on old failures the lower bound is 331 exchanges. The unrestricted K51 conjecture still requires all colors to connect on a single layout. [Earlier simultaneous-repair argument](alternating-repairs.md)

## Counting only connected shores

Complete each color to a perfect matching by adjoining the singleton. Let A be the smaller side of the designated matching and B a possible smaller closed support of an opposing matching. Sizes of ordinary sides are multiples of three. Count partitions refining A such that both its shores are connected. To count old B cuts, refine each shore into its intersections with B and its complement. For a new B cut after an exchange, refine by the inverse image of B under that exchange.

Consider two such cells of a single shore. Drawing arbitrary triples within the two cells is equivalent to fixing those triples and relabeling inside each cell. If the singleton lies on the shore, contract its matching edge and mark the block of its ordinary partner. That block then has two remaining sockets. Let U and V count the sockets in the cells and let h be the number of matching edges between them. The number of pairings with these parameters is
$$
T(U,V,h)=\binom Uh\binom Vh h!\,(U-h-1)!!\,(V-h-1)!!.
$$
An odd or negative remaining socket count has zero pairings. Zero remaining sockets have one pairing. Permutations within the two cells act transitively on the matchings with this crossing count, after fixing the special partner when present. Thus the fraction of connected pairings equals the fraction of connected triple refinements for the fixed matching. Compute the connected count by subtracting according to the component of a distinguished block. Choose the other blocks in its component, allocate its crossing edges, and multiply the connected count inside by the unrestricted count on the rest. The two A-shores refine independently.

For an exchange, one point changes cell on each shore. A point on an internal matching edge increases the crossing count by one. A point on a crossing edge decreases it by one. Moving the singleton's ordinary partner changes the marked cell and leaves the crossing count of the remaining sockets unchanged. The two possible directions of exchange are distinguished by the intersection size modulo three, as in the earlier four-cell calculation. These counts include every newly aligned opposing cut, even if the proposed exchange fails to repair the chosen color. The latter cases may be safely charged.

## The joint budget

Write E for the number of eligible layouts, G for their total candidate repairs, and M for the maximum number of exchanges across A. At K51, M is 648. For a particular pair of matchings the cycle calculation gives O, the total number of old opposing cuts, and N, the total number of opposing cuts created by an exchange. Both totals count only eligible starting layouts. The number of old failed colors is bounded by their total number of old smaller cuts.

Suppose every layout with fewer than t old opposing failures has at most k clean repairs. A layout with f failed opposing colors has at most k + (M−k)f/t clean repairs, because f ≥ t covers its entire capacity. After adding the new-cut charge, summing over layouts and multiplying by t, this would give
$$
tG\le tkE+50\max_{\text{rooted pair types}}\bigl(tN+(M-k)O\bigr).
$$
For t = 5 and k = 49, the census gives E = 121689686656999440402245222400000000, G = 77737094082128360868855939072000000000, and maximum joint charge 7174308068604439300588526968504320000. These integers violate the displayed inequality. Similar comparisons give 127 repairs with at most five other failures and 172 with at most six. To prescribe a set of initially connected colors, charge old cuts only for colors in that set. Restoring a deleted singleton gives the same bounds for K52.

| Order | Sizes of the two shores in triples | Clean exchanges without a limit on old failures |
| --- | --- | ---: |
| K27 | 4 and 5 | 7 |
| K33 | 5 and 6 | 49 |
| K39 | 6 and 7 | 117 |
| K45 | 7 and 8 | 213 |
| K51 | 8 and 9 | 331 |

The exact integer census traversed all rooted alternating cycle types for each order. Direct enumeration independently checked every K9 partition and swap and two-cell refinements through fifteen vertices. Lean verified the joint averaging argument and the strict K51 numerical comparison in its kernel. [Census](conditional_swaps.py) · [Direct checks](check_conditional.py) · [Lean proof](ConditionalRepairs.lean) · [Hosted replay](https://github.com/NOELOO6/wild-number/actions/runs/47093830097)
