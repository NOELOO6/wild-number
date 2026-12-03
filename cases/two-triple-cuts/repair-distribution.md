# How many exchanges can repair the last disconnected color?

Every minimum proper coloring of K51 has a layout of 34 wild edges which wins outright or has a single failed color that **at least 338 ordinary vertex exchanges** can repair. In the corresponding K52 layout, allowing exchanges with the singleton gives **at least 372** repairs of the same color. Both bounds hold on the same choice of layout. At least 381 layouts per million qualify for each prescribed singleton. A further selection gives at least twelve repairs preserving any three other colors chosen after the layout. [Three-color protection](protected-repairs.md) The full conjecture remains open at both orders.

The earlier lower bound of 248 applies to *every* qualifying layout with two long components. The stronger bound comes from selecting among the layouts guaranteed by the forest sieve. The argument also gives repair counts at all the smaller open odd orders and their even successors. [Pointwise swap counts](swap-repair.md) · [Forest sieve at K51](near-long.md)

## Counting the two components

Complete the odd-order coloring at a prescribed root. Fix its singleton slot and partition the other slots into triples, together with one block of size four or five when the order requires it. Assign the ordinary vertices to slots by a uniform permutation. Each layout has the same number of assignments. For **each fixed color**, this gives a uniform pairing of all slots. Indeed any two pairings can be carried to one another by a permutation fixing the singleton slot, by first mapping its partner and then mapping all remaining paired slots. The different colors need no independence.

In a disconnected color with exactly two components, let the root belong to the first. Write $v_A,v_B$ for the counts of ordinary slots and $i,j$ for the respective numbers of bridges after contracting the blocks. The rooted matching edge always contributes one bridge. The counts of ordinary exchanges and of exchanges including the option of moving the singleton are
$$
R=v_Av_B-(2i-1)2j,\qquad T=R+v_B-2j.
$$
An exchange must select one endpoint from each component. It joins the components exactly when the two selected matching edges are not both bridges. Root exchanges require a nonbridge in the other component. [Swap proof](swap-repair.md)

To count by bridge number, write $C_d(z)$ for the sum of $z^i$ over connected pairings of a specified collection $d$ of labelled blocks with individually labelled sockets. Let $P(m)$ count all pairings of $m$ sockets, with $P(0)=1$ and $P(m)=0$ for odd $m$. For each nonempty proper subset $A$ of the blocks containing a fixed first block, let $B$ be its complement. Classifying the component of the first block determines
$$
C_d(1) = P(m_d)-\sum_{A} C_A(1) P(m_B).
$$
For each socket $s$ in a shore $A$, write $A-s$ for the same blocks with that socket removed and put $O_A(z)=\sum_s C_{A-s}(z)$. A lone block with zero sockets has one connected empty pairing. A zero-socket block alongside another block gives zero connected pairings.

Now mark one bridge in a connected pairing. Its removal uniquely determines the two shores, their endpoint sockets and a connected pairing on each shore after opening its socket. Conversely gluing each such pair creates the marked bridge. Every old bridge remains a bridge and each old nonbridge remains on its cycle. Hence
$$
C'_d(z)=\sum_A O_A(z)O_B(z).
$$
Recover the positive coefficients by integer division by their bridge number and the constant coefficient from $C_d(1)$. Both recurrences only use smaller shores. Blocks of the same degree can be grouped by multiplying by the number of ways to select their labels. Loops and parallel matching edges are retained.

For $t$ ordinary triples, choose the $a$ triples on the rooted side in $\binom ta$ ways and, if present, place the larger block on either shore. Multiply the two bridge coefficients and this binomial factor. Keep connected shores only. At K51 impose at least three triples on *both* shores. The tables below with two-triple minimum use the earlier sieve that clears all rooted free-triple cuts. A shore without the larger block must then contain at least two triples. A single nonroot triple already has odd socket count. A shore consisting of the larger block, possibly with the root, is included whenever its parity permits it.

## The strict probability bound

At K51 there are $P(52)=2,980,227,913,743,310,874,726,229,193,921,875$ pairings. Exactly $36,124,178,328,707,746,090,125,312,000$ have two long components and miss at least one of $R\ge338$ and $T\ge372$. Call this number $W$. The forest sieve gives a proportion at least $1/1000$ of layouts with no short cut and at most one excess component. If any color is weak, the union bound costs at most $51W/P(52)$. Subtracting leaves
$$
\frac{1}{1000}-\frac{51W}{P(52)}
=\frac{12145922623743413}{31811040034366901000}>\frac{381}{10^6}.
$$
In a K51 counterexample every one of the 338 or more ordinary repairs at such a layout must spoil some other color. At K52 the same obstruction must cover at least 372 repairs when the singleton may move.

## Other orders

Each row gives simultaneous lower bounds at a suitable layout for each minimum proper coloring. The first count keeps the prescribed singleton fixed. The second allows it to move in the even successor. K15 already had a pointwise count of 44 for its six-vertex failure. The fraction used at K15 is 20,300/1,401,400. The remaining rows use the respective near-winning fractions in the one-failure theorem. [K15 repair classification](../k15/swap-protection/) · [One-failure bounds](one-failure/)

| Odd and even orders | Ordinary | Including singleton | Odd and even orders | Ordinary | Including singleton |
| --- | ---: | ---: | --- | ---: | ---: |
| 15 / 16 | 44 | 48 | 35 / 36 | 168 | 172 |
| 19 / 20 | 60 | 64 | 37 / 38 | 172 | 176 |
| 21 / 22 | 72 | 76 | 39 / 40 | 184 | 188 |
| 23 / 24 | 96 | 100 | 41 / 42 | 204 | 208 |
| 25 / 26 | 84 | 88 | 43 / 44 | 208 | 212 |
| 27 / 28 | 104 | 108 | 45 / 46 | 224 | 228 |
| 29 / 30 | 132 | 136 | 47 / 48 | 240 | 244 |
| 31 / 32 | 108 | 112 | 49 / 50 | 248 | 252 |
| 33 / 34 | 144 | 148 | 51 / 52 | 260 | 264 |

The last row uses the more numerous layouts clearing rooted single-triple cuts. Requiring the stronger forest conditions gives the 338 and 372 bounds above. The entries are guaranteed repairs of a sole failed color if one occurs. Several even orders already have a separate full solution.

Lean checks the finite counting implication in its kernel and verifies all nineteen strict budgets by native evaluation of the bridge recurrence. The pairing bijections and their application to colorings are proved above. An independent Python implementation enumerates labelled pairings for 78 small degree profiles, tests connectivity after deleting each edge, and replays the integer counts. Run `python3 cases/two-triple-cuts/repair_distribution.py` from the repository root. [Lean verification](RepairDistribution.lean) · [Independent checker](repair_distribution.py)
