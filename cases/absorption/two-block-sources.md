# Choosing the last endpoint on K35

Every minimum proper coloring of K35 has wild number **24**. Reserve a uniform pair $P$, draw its edge, and partition the other 33 points into eleven triples. Draw a tree on each triple. At least **3,629 per million** of these layouts admit a final edge from $P$ connecting all 35 colors. The general lower bound is 24. [Lower bound](../../verification/exact/UniversalLower.lean) · [Graph repair](AbsorbEdge.lean)

## When an endpoint is excluded

Complete each color to a perfect matching by adjoining the root $z$. Write $Z$ for the event that no free triple is closed together with $z$ in any color. For a color different from the color of the edge $P$, call its component containing $P$ the source. Call a disconnected color easy when it has two components and its source contains one or two free triples. Each such color can be repaired by any endpoint outside its source. Let $S$ be the set of singly excluded blocks and $Y$ the family of distinct excluded two-block sets. These sets are obtained from the easy colors.

Let $D$ sum the numbers of components minus one for the remaining nonspecial colors. Add twice the number of components minus one on the outside of the special color, whose reserved edge is isolated. For $D\le1$ that outside is connected. If $D=1$ there is exactly one further hard color and it has two components. Let $F$ be the blocks in its component away from $P$. On $Z$ it has at least two blocks, since a closed one-block far side must contain the root. It has at most eight, since otherwise its source has at most two blocks. A nonspecial source with zero free blocks is impossible by parity and the fact that the edge of $P$ has another color.

If $F$ is covered by the easy exclusions, at least one of these occurs.

- All its blocks are in $S$.
- $F$ itself belongs to $Y$.
- Some member of $S$ lies outside some member of $Y$.
- $Y$ has at least two members.

Indeed with just one two-block set $B$ and every singleton inside $B$, a covered far side of size at least two must equal $B$. With $D=0$ an endpoint anywhere outside the exclusions works. If every block is covered and $Y$ is nonempty, there are at least two units of interference from singletons outside a two-block set and unordered pairs of distinct two-block sets. With one set, it leaves nine other blocks. With two sets, some singleton lies outside their union. With three sets their pairs alone suffice. [Lean endpoint alternatives](ExcludedPairs.lean)

Consequently on $Z$, twice the indicator of failure is at most
$$
 D+B+2\,1_{\text{all blocks in }S}
 +\sum_{A\in Y}|S\setminus A|+\binom{|Y|}{2}+C.
$$
Here $B$ counts nonspecial closed far sides of two through eight blocks contained in $S$. The collision count $C$ counts a two-block exclusion whose two blocks form a closed far side for another nonspecial color. This inequality also covers $D\ge2$.

## Charging connected components

For the base contribution $D$, use the random reserved-set calculation with zero, one and two prescribed root-forbidden triples. Omit the connected source when its size is one or two, and in that case add the small-component count on its exterior. The first count already accounts for other small components, so the correction restores a possible missing unit when the exterior is disconnected. In detail, with an omitted source and $k\ge2$ exterior components, at least $k-1$ units come from exterior components small relative to eleven, and at least one more comes from counting those small relative to the exterior. Parity puts the root in a one-block source and outside a two-block source. The special outside retains weight two. [Component counts and planted moments](marked-components.md)

For the initial avoidance probability one can run the rooted recurrence directly on 35 points. In a region with $q$ points and $q\bmod3$ vertices reserved, a specified triple occurs with probability $\lfloor q/3\rfloor/\binom q3$. Conditional on its occurrence, the remaining layout is uniform with the same number of reserved vertices. Thus this ratio replaces $1/\binom{q-1}{2}$ in every level of the Bonferroni recurrence. A region with fewer than three points has avoidance probability one. [Recurrence](avoidance.cpp)

## Far sides covered by singleton exclusions

Fix $P$. Among nonspecial colors, 32 have no edge inside the frame $z\cup P$. For each such color a one-block source forces its triple to be the three external frame partners. In each of the two colors joining $z$ to $P$, the triple must contain the remaining partner and an ordinary matching edge. Thus there are at most $g=32+2\cdot16=64$ potential singleton exclusions. Their pair degree is at most five. For the first 32 colors, the partner of one specified vertex belongs to the three-point frame. Each of the other two colors gives at most one triple containing a given pair. On $Z$ only potential exclusions that are also free of root marks need be counted.

For a far side of $j$ triples, put $a=j\bmod2$. For the first group of $M=32$ colors the side contains $a$ mandatory partners of the root and $b=(3j-a)/2$ edges out of $k=15$. For $M=2$ joined colors only even $j$ is possible, and then $a=0$, $b=3j/2$, $k=16$. Each group supplies $M\binom kb$ labeled supports. Put $p_i=\binom bi/\binom ki$. An eligible singleton triple needs three selected matching edges, with two exceptions. One of its internal edges can have the color, or it can contain the mandatory root partner. There are at most three colors of each kind, the latter only when $a=1$. Both exceptions in one color would make the triple root-forbidden. A triple containing a mandatory outside vertex cannot occur.

Averaged over the group and uniform closed supports, the chance that the first uniform block of the side is an eligible singleton is at most
$$
 \min\left(1,\frac{g}{\binom{3j}{3}}\left[p_3+
 \min\left(1,\frac{3+3a}{M}\right)(p_2-p_3)\right]\right).
$$
For each later block on $q$ unexposed points use $\min(1,5/(q-2),g/\binom q3)$ from pair degree and total size. The exterior is an independent uniform partition conditional on the support. Multiply by its uniform upper avoidance bound to charge $B$. The successive-block bound alone applies to the event that every block belongs to $S$. [Exact calculation](small_source.py)

## Two colors excluding endpoints

The three remaining interference terms can be bounded using distinct ordered colors. A color has only one source. For a collision the second color is the hard color when $D=1$. Drop the connectedness requirements and count closed supports of the prescribed sizes. For a singleton source the closed support is $z$, $P$ and one triple. For a two-block source the closed support is $P$ and two triples. The far side in a collision is the two triples without the root.

| Interaction | Intersection | First only | Second only | Outside |
| --- | ---: | ---: | ---: | ---: |
| Singleton outside the two-block exclusion | 0 | 3 | 6 | 24 |
| Two disjoint two-block exclusions | 0 | 6 | 6 | 21 |
| Two two-block exclusions sharing a block | 3 | 3 | 3 | 24 |
| Two-block exclusion equal to a far side | 6 | 0 | 0 | 27 |

The cells omit $P$ and $z$. The union of two perfect matchings is a collection of even alternating cycles. Its rooted type is specified by the half length of the root cycle and the sorted remaining half lengths, all at least two and summing to 18. This gives 231 types. For each type enumerate the two closed supports as unions of matching edges. Select $P$ in their ordinary intersection in the first three rows, and in the first-only part in the last. Discard choices where $P$ is an edge of either color. The intersection size before removing $P$ determines the four free cell sizes. [Rooted cycle census](source_pairs.cpp)

Let $W_h=(3h)!/(6^h h!)$. A compatible pair of supports and choice of $P$ has weight $\prod_i W_{q_i/3}/[\binom{35}{2}W_{11}]$, since free triples must respect the cells of sizes $q_i$. Conditional on this event the four partitions are independent. Bound $Z$ by the product of their upper avoidance bounds. Divide the two double-exclusion rows by two to forget the ordering. Maximize the weighted sum of all four rows over rooted types and multiply by $35\cdot34$.

## Replay

From the repository root run

```sh
python3 cases/absorption/marked_components.py 35
```

The checker uses exact fractions and outward-rounded avoidance intervals. Over all feasible numbers of distinct root-forbidden triples, the smallest certified fraction occurs at 499. The endpoint alternatives are ordinary-kernel Lean theorems. The counting reduction, matching census and final estimate are the written proof and finite calculation above.
