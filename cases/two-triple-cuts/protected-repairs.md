# K51 repairs that preserve any three other colors

For **every** minimum proper coloring of K51 there is a 34-edge layout which either wins or has the following property. Choose **any three** of its fifty connected colors. At least **twelve distinct ordinary vertex exchanges** join the two components of its failed color and preserve all three chosen colors. The choice of layout works for every choice of the three. It also has at least 338 ordinary repairs overall, and at least 372 repairs when the singleton is allowed to move at K52. This gives a restriction on any counterexample. It remains open whether one exchange can preserve all fifty colors. [Starting layout and repair distribution](repair-distribution.md)

## Counting what one connected color can spoil

Work on the contracted graph of one connected color. There are eighteen blocks, seventeen of degree three and a singleton of degree one. Let $b$ be the number of bridges. Take an edge $e$ that is not a bridge. In the connected graph obtained by removing $e$, the only edges that can be paired with $e$ in a two-edge cut are the new bridges separating its ends. They form a path in the tree obtained by contracting everything between them. Adding $e$ back closes this path. If there are $q-1$ such edges, their removal together with $e$ leaves $q$ connected pieces around a cycle. This description includes the cycle of length two. A loop has no partner.

Equivalently, two distinct nonbridges form a cut precisely when every cycle containing either one also contains the other. This partitions the nonbridges into classes, with singleton classes contributing no pairs. For a class of size $q\ge2$, each of its $q$ pieces has two departing edge ends. Since every original block has odd degree, each piece has even cardinality, hence at least two blocks. Thus $q\le9$.

Take all bridges and all but one edge of each nontrivial class. They form a forest, since a cycle using a retained class member would also use its omitted member, and a bridge lies on no cycle. Therefore $\sum(q-1)\le17-b=h$. The number of ordinary spoiling swaps is
$$
(b-1)^2+\sum q(q-1)\ \le\ (b-1)^2+\min\{9h,h(h+1)\}.
$$
Here the singleton excludes one spoiling swap for each pair containing the root bridge. [Exact spoiler formula](swap-repair.md)

## Restricting swaps to the smaller shore

Write $m=3s$ for the number of ordinary vertices on the smaller shore of the failed color. For each fixed vertex $x$, a different matching edge supplies at most one possible spoiling partner $y$. For a bridge only another bridge can participate. For a nonbridge only the other members of its class can participate. The degree of $x$ in the graph of spoiling swaps is at most $k=\max(8,b-1)$, and at most eight for a nonbridge endpoint. Thus $km$ bounds cross-shore damage even before removing swaps internal to the shore.

Let $u$ count the shore's triples with all three incident matching edges bridges. Every other shore triple has at most one bridge endpoint. Two bridges at a loopless cubic vertex force the third edge to be a bridge, since a cycle would need a second nonbridge there. A loop uses two endpoints and leaves only one bridge. The $s-u$ triples therefore save at least $2(s-u)(k-8)$ from the bound.

Each pair of all-bridge triples saves another eight. To see this, regard them as distinct trivalent vertices $U,V$ of the bridge tree. Each has one incident edge pointing toward the other triple and two pointing away. At $U$ the endpoint on its edge toward $V$ forms a spoiling swap with each of the two endpoints at $V$ on edges pointing away from $U$. Removing the two selected edges leaves a middle part and two end parts. The exchange closes the cut between the middle part and the two end parts. Reversing $U,V$ gives two further swaps. These four internal swaps are distinct, including when $U,V$ are adjacent. Each was counted twice in the sum over the $m$ vertices, and none crosses the shore. Different pairs of triples account for different internal swaps.

Combining both bounds, the damage from this color across the shore is at most
$$
D(b,m)=\min\left\{(b-1)^2+\min(9h,h(h+1)),\;
km-\min_{0\le u\le s}\left[2(s-u)(k-8)+8\binom u2\right]\right\}.
$$
For a connected color with at most thirteen bridges, the maximum $D_m$ over $1\le b\le13$ is as follows.

| Smaller shore $m$ | 9 | 12 | 15 | 18 | 21 | 24 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Maximum cross-shore damage $D_m$ | 92 | 120 | 148 | 164 | 164 | 164 |

## Selecting a single layout

Use the same uniform pairing model and the same one-in-a-thousand forest bound as for the 338 repairs. For each color discard two disjoint events.

* Its matching is connected with more than thirteen bridges. There are $15,869,484,256,103,423,469,748,224,000$ such pairings.
* Its matching has exactly two long components and misses one of the thresholds $R\ge338$, $T\ge372$, or $R\ge3D_m+12$. There are $41,661,435,042,159,724,056,545,280,000$ such pairings.

The sum, multiplied by 51, costs less than $1/1000$ of all pairings. More than 15 layouts per million remain even after the union bound. Every connected color at such a layout spoils at most $D_m$ of its failed color's repairs. Three specified colors together spoil at most $3D_m$, proving the claim. Earlier work at K15 preserves any five specified connected colors by a shape-specific enumeration. [K15 result](../k15/swap-protection/)

Lean checks the two recurrence counts by native evaluation, the strict integer inequality in the kernel, and the finite union argument in the kernel. The graph arguments are given above. The Python replay independently computes the bridge counts and both filtered populations. [Lean audit](RepairDistribution.lean) · [Independent replay](repair_distribution.py)

For a prescribed color, counting alternating cycles gives a separate layout with 280 exchanges repairing that color while preserving every previously connected color. The starting layout can have several failed colors. [Alternating-cycle proof](alternating-repairs.md)
