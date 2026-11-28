# Five prescribed colors with all ordinary K15 cuts clear

Name any five colors in a minimum proper coloring of K15. There are at least **six distinct partitions** into five triples such that every color crosses every union of two triples and all five named colors are connected. The same four of their missing vertices lie in just two triples in all six partitions. Drawing two wild edges in each triple costs ten edges. The statement also holds in a minimum coloring of K16 with any prescribed singleton root, using the partners of that root in the five named colors.

## Extending four of the five root partners

Complete the odd coloring to disjoint perfect matchings by adding the root $z$. The five named colors have five different root partners. Let $M$ be these five vertices. A seven-set is admissible if it contains at most two matching edges of each color. There is a choice of four vertices of $M$ such that these four together with $z$ extend to at least three admissible seven-sets. Lean proves this for an arbitrary one-factorization of a sixteen-point set in its ordinary kernel. [Frame theorem](PaletteFrames15.lean)

Consider first any five-set $B$. If $k$ colors have two edges in $B$, then $10-2k$ colors have one. A two-edge color has exactly one external partner of a vertex of $B$. Remove the set of all such partners, of size $p\le k$, from the eleven exterior points. Write $u=11-p$. In a two-edge color an added pair of remaining points can spoil admissibility only by being an edge of that color. There are at most $\lfloor u/2\rfloor$ such pairs. A one-edge color has three external partners. Both points would have to come from these three, giving at most three pairs. A zero-edge color gains at most two edges.

The number of admissible extensions is therefore at least
$$
 \binom u2-k\lfloor u/2\rfloor-3(10-2k).
$$
This is at least three whenever $k\le4$ or $p\le4$.

Apply the bound to the five subsets obtained by deleting one member of $M$ from $B_6=\{z\}\cup M$. If one deletion has $k\le4$, use it. Otherwise every deletion has five two-edge colors and no one-edge color. A color with exactly one edge inside $B_6$ would keep that edge on deleting an ordinary point off it. A color with exactly two internal edges would retain just one on deleting an ordinary endpoint of one of them. Thus every color has zero or three edges in $B_6$. The colors having two edges after a deletion were all perfect matchings within $B_6$. Their only external partner on the five-set is the single deleted point. This gives $p=1$ and the bound applies again.

## Selecting the two triples

Fix one of the admissible extensions $B_7$. There are ten unordered splits of $B_7\setminus\{z\}$ into triples $A,B$. In any named color whose root partner lies in these six points, at most one split closes $z\cup A$ or $z\cup B$. Its root edge is already inside $B_7$, so there is at most one further internal matching edge. The triple comprising the root partner and that edge, when it exists, determines the split. None of the three exterior triples can be closed with the root in this color.

If the fifth partner is also inside, at least five splits avoid all five colors' root cuts. The ordinary-cut completion theorem applies to each. If the fifth partner is outside, avoid the at most four splits forbidden by the other four colors. Also exclude splits with two edges of the fifth color going from $A$ to $B$. When two such internal matching edges are available, exactly four of the ten splits separate both pairs. The fifth color automatically avoids root cuts on $A$ and $B$. At least two splits remain. For each, the designated-color completion theorem clears every ordinary cut and also clears the fifth color's exterior root cuts. The six-block cut classification then makes all five colors connected. [Two-triple and designated-color completion theorems](two-prescribed.md) · [Cut classification](../../k16/last-two/GraphCuts.lean)

The four chosen partners cannot fit in a single triple. In a resulting partition they determine the unique pair of triples covering them, and hence the seven-set and its split. The three extensions and two splits per extension therefore give at least six different full partitions.

The frame-selection theorem and its deletion lemma use only ordinary Lean kernel axioms. The earlier completion theorem uses the native evaluator for its matching prices and nine-point blocker catalogue. The combination and the distinctness count are the argument above. [Frame verification](../../../verification/graph-bounds.sh) · [Completion verification](../../../verification/replay.sh)
