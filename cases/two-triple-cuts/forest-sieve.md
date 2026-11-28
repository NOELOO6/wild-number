# Thirty-eight wild edges on K57 and K58

Every minimum proper coloring of K57 admits at least **10 winning partitions per million** partitions into nineteen triples. Drawing a tree on each triple uses 38 wild edges. The lower bound for minimum proper colorings gives equality. Restricting a coloring of K58 to 57 vertices and restoring the omitted vertex gives the same value on K58. The counting proof below uses a Python and C++ certificate. Lean proves the alternating inequality used in its first step. [Lower bound and even transfer](../../verification/exact/UniversalLower.lean) · [Lean forest inequality](ForestSieve.lean) · [Certificate replay](forest/verify.py)

## The two short cuts

Write $n=57$, $k=28$, $t=19$ and $w=\binom n2$. Augment the coloring with a root so that every color becomes a perfect matching. Each has $k$ ordinary matching edges. A partition disconnects a color only if some connected component occupies at most nine triple blocks. The root lies in the component exactly when its block count is odd, by evenness of a union of matching edges. The root has a partner, so a component must meet at least one block. Thus components of one block come from triples $H$ closed together with the root. Components of two blocks come from ordinary six-sets $J$ closed in some color. On avoiding $H$, every realized member of $J$ disconnects at least one color.

There are $m$ distinct rooted triples and $w$ labels, with each triple having multiplicity $1\le f_T\le3$. There are $L=n\binom{k}{3}$ six-set labels and $L-D$ distinct six-sets. Denote by $b_S$ the number of subdivisions of $S\in J$ into two triples outside $H$. Every six-set has ten subdivisions. Write $F_{10}=\sum_{S\in J}(10-b_S)$, $X=10D+F_{10}$ and $b=\sum b_S=10L-X$. In the full region let $g=n-6+3(k-2)$. The following constraints follow by counting six-sets through a rooted triple and counting shared six-sets of two colors:
$$
 H_* = mg-w(k-3),\qquad
 \max\left(\left\lceil H_*/10\right\rceil,
           \left\lceil(H_*-9D)/2\right\rceil\right)\le F_{10}\le H_*,
 \qquad D\le8w+\min(w,\lfloor3(w-m)/2\rfloor).
$$
Here $H_*$ counts rooted triples in labeled six-sets. Each lost label of a multiply marked six-set costs at most nine such incidences. A subdivision contains at most two forbidden triples. For the bound on $D$, a pair of colors has at most eight ordinary common sixes unless its root cycle has length four, in which case it has at most nine. A rooted triple with $f$ labels contributes $\binom f2$ such unordered color pairs, which is at most $3(f-1)/2$. [Six-set incidence bounds](subdivision-loss.md) · [Common-six packing](remaining-regions.md) · [Lean packing lemma](CommonSixes.lean)

## Forests on triple blocks

A fixed list of $h$ disjoint triples is present in the random partition with probability
$$p_h(q)=\prod_{i=0}^{h-1}\frac{q/3-i}{\binom{q-3i}{3}}$$
in any $q$-point region. After planting these blocks the remaining partition is uniform. Write $P_H(Q)$ for its rooted-triple avoidance probability in a region $Q$. Use the existing directed lower and upper bounds indexed by $q=|Q|$ and $v=|H\cap\binom Q3|$. [Rooted avoidance recurrence](../absorption/conditioned.md) · [Pair-incidence refinement](subdivision-loss.md)

On a partition avoiding $H$, draw an edge between two blocks whenever their union lies in $J$. Fix a common total order on candidate edges. From every cycle delete its largest edge, calling the remaining path a broken circuit. Count edge subsets containing no such path. If the graph is nonempty, toggling its largest edge preserves this condition. Consequently the alternating face count through degree $d$ equals $(-1)^d$ times the number of allowed $d$-edge subsets that omit this largest edge. If the graph is empty, its alternating count is one at every degree. Odd degrees therefore give lower bounds and even degrees upper bounds on simultaneous avoidance. Every counted subset is a forest, and broken-circuit avoidance factors over its nontrivial components since a broken circuit is a connected path. [Lean toggle and sign theorems](ForestSieve.lean)

First count the forests consisting only of separate edges. Let $G_{d,i}$ be the remaining alternating sum when $i$ disjoint edges have been selected, including the requirement that all other blocks avoid $H$. For each region,
$$
G_{d,d}(Q)=P_H(Q),\qquad
G_{d,i}(Q)=P_H(Q)-\frac{p_2(q)}{i+1}
       \sum_{S\in J,\ S\subseteq Q} b_S G_{d,i+1}(Q\setminus S).
$$
The denominator removes the orders of the disjoint edges. The two-block subdivisions counted by $b_S$ are already clean.

Let $W(Q)$ count ordered wedges, consisting of a clean center block and two disjoint clean leaves, each making a marked six-set with the center. A three-vertex path accounts for two ordered wedges and one allowed spanning tree. A triangle accounts for six wedges and two allowed trees. Thus the expected three-vertex tree count lies between $p_3(q)W(Q)/3$ and $p_3(q)W(Q)/2$. A clean triple has at most
$$\delta(q)=\min\left(\binom{q-3}3,\ \min(n-6,q-3)+3\lfloor(q-4)/2\rfloor\right)$$
neighbors. Its three root-partner colors and three internal-edge colors are distinct. Each color of neither kind forces the other triple, and the partner of any fixed center point limits the number of such colors to $q-3$. Each internal-edge color forces one point and can add at most $K=\lfloor(q-4)/2\rfloor$ pairs. Neighbors arising from the same one of these three groups intersect. With $b_Q=\sum_{S\subseteq Q}b_S$, this gives, at the sizes used for wedges,
$$W(Q)\le\min\left((\binom q3-v)[\delta(\delta-1)-3K(K-1)],                2b_Q(\delta-1),\ 2b_Q\binom{q-6}3\right).$$
For the first bound one may fill each group of candidate neighbors to its upper capacity. The number of admissible ordered pairs increases under filling, and ordered pairs from the same internal-edge group are excluded.

For a connected tree on $h\ge4$ blocks, use the $h^{h-2}$ labeled spanning trees and divide by $h!$. In each labeled tree fix a three-vertex path, place it as an ordered wedge, then attach the remaining leaves one at a time. This bounds its mean by
$$\frac{h^{h-2}}{h!}p_h(q)W(Q)\prod_{s=4}^{h}\delta(q-3(s-2)).$$
For depth $d\le5$, start with $G_{d,0}$. Add each single connected tree of size $h\ge3$ with sign $(-1)^{h-1}$, multiplying its placement rate by the disjoint-edge sum of depth $d-h+1$ on the complement. Also count two disjoint trees of sizes $(3,3)$ with factor $1/2$ and positive sign at $d\ge4$, and sizes $(3,4)$ with negative sign at $d=5$. These exhaust the possibilities up to five edges. The second tree is bounded on the region left by the first. The checker uses interval multiplication, including when a truncated sum is negative. The maximum of zero and the odd truncation lower bounds gives a lower bound on the probability $P_{\rm short}$ of avoiding both short cuts.

## Counting incidences in the full graph

For an ordered pair of distinct colors $c,d$, contract the matching edges of $c$ in their alternating cycles. This gives cycles of lengths at least two, with doubled adjacency on a two-cycle. Distinguish the vertex containing the root, and choose its successor along the edge of $d$ incident to the root. Choose three contracted vertices avoiding the root vertex. They specify an ordinary six-set closed by $c$. Record $u$, whether the three include the distinguished successor, and $i$, their number of internal $d$-edges. Record also whether the root cycle has length two after contraction. The checker enumerates all cycle lengths summing to 29, all choices of root cycle, and all three-vertex subsets. For a fixed type let $N_{ui}$ be the resulting counts.

An ordinary six-set of this type meets $z=6-2i-u$ other ordinary $d$-edges in one point each. It avoids $a=k-i-z$ ordinary edges. The counts of $d$ six-sets disjoint from it and meeting it in three points are $\binom a3$ and $\binom z3+iza$. Equal colors contribute $L\binom{k-3}3$ disjoint pairs and zero wedges. Summing $N_{03}$ counts the ordered pairs of labels of the same six-set, between $2D$ and $5D$. The root-square flag over ordered pairs sums to between $2(w-m)$ and $3(w-m)$ by the rooted-triple multiplicities. To bound a score over all pairs, the checker bounds its value on every type by a plane in these two statistics, then sums the plane using their bounds. It obtains upper bounds by reversing the signs.

Ordered pairs of labeled sixes meeting in three points specify a center and two ordered leaves. Remove duplicate labels at cost at most $40Dg$: each duplicate has twenty oriented subdivisions, with two possible wedge edges and at most $g$ choices for the other leaf. At a forbidden center $T$ the labeled degree equals $\tau(T)=g-(k-3)f_T$. Remove at most $\sum_{T\in H}\tau(T)(\tau(T)-1)$ more wedges. Its upper bound follows from the chord between $f=1,3$ and $\sum f=w$. There are at most $2X-H_*$ oriented edges with clean center and forbidden leaf. Indeed $2X$ counts oriented lost subdivisions with all their lost labels, and $H_*$ of these orientations start at forbidden centers. Each remaining forbidden leaf destroys at most $2(g-1)$ ordered wedges. This gives the full-region lower bound for $W$. Its upper bound also uses the raw cycle-type census.

## Bounds after deleting vertices

For a region let $r$ count labeled six-sets. If $i_c$ counts its internal matching edges of color $c$, then $r=\sum_c\binom{i_c}3$ and $\sum i_c=\binom q2$. Convexity gives a lower bound $r_-$ by balancing the $i_c$ and an upper bound $r_+$ by filling their allowed interval at the two ends. Local excess and local subdivision loss are bounded by the full-region excess and loss. Writing subscripts $-,+$ for interval endpoints gives
$$
\max(0,10\lceil r_-/5\rceil-F_{10,+},10r_- -X_+)\le b_Q
 \le\min(10L-X_-,10r_+).
$$
Also $b_Q\ge10\max(\lceil r_-/5\rceil,r_--D_+) - v[n-3+3\lfloor(q-4)/2\rfloor]$, since every spoiled subdivision has a forbidden half. If $s=3$ or 6 points are deleted, let $i,a,e$ be the matching-edge counts inside the deleted points, inside the remainder and across the split. The checker tests affine minorants of $\pm\binom a3$ in $1,i,e,a,\binom{i+e+a}3$ on every feasible triple. Summing over colors bounds the number of raw sixes after deletion in terms of the parent raw count. [Checked regional prices](forest/region-prices.txt)

To average an affine child bound $A+Bv'+Cb'$ over weighted sixes, one needs $\sum_S b_Sv(Q\setminus S)$ and $\sum_S b_Sb(Q\setminus S)$. Put $\mu_S=10r_S-b_S$ where $r_S$ is the six-set multiplicity. Its regional total is $10r-b_Q$, between zero and $X$. For the first sum, count raw sixes outside each of the $v$ triples and subtract the lost subdivisions, using the feasible range of $v(Q\setminus S)$ for each loss. At the root the raw disjoint incidence is exactly
$$m[L-3d_1+3d_2]-H_*,\qquad
d_1=(n-1)\binom{k-1}2,\quad d_2=\binom{k-1}2+(n-3)(k-2).$$
These are the vertex and pair degrees of the labeled six-sets. For the second sum, exchange the two disjoint six-sets in the same way. Expanding $(10r_S-\mu_S)(10r_R-\mu_R)$ gives another bound using the raw disjoint-pair count, the two linear losses and the nonnegative product, whose sum is at most $(\sum\mu_S)^2$. At the root the cycle census bounds the raw pair count. The checker takes the intersection of these bounds with the direct bounds from the remaining region. It covers every feasible $v$ and integer interval of $b_Q$. Trial slopes for the child probabilities are rounded to integers and the intercepts are enforced at both ends of every cell. [Regional recurrence and cycle census](forest/forest_bounds.hpp)

## Connected components on three to nine blocks

For each colored connected component of size $j=3,\ldots,9$, let $Q$ be its exterior ($q=n-3j$). With the component exposed, the exterior layout is uniform. Charge this component only if the full layout avoids both short cuts. Summing these charges bounds the probability of any long obstruction after short-cut avoidance.

For the starting charge, bound $P_H(Q)$ by an affine majorant in the number of exterior forbidden triples. The mean number of such triples, weighted by the component occurrence, is $\binom{q-1}2$ times the mean number of realized forbidden blocks outside. This follows by uniformity of the exterior. The latter is computable by planting a forbidden triple. The populations of pairs (forbidden triple, color), by (root partner in triple, internal edge), are $(n-6)m+w,3m-w,3m-w,w$ in lexicographic order. The coefficients consequently give an affine bound in $m$.

While requiring the exterior to avoid rooted triples, subtract a lower bound on the probability of an interior forbidden block or any ordinary marked subdivision with both halves clean. Write their counts as $x=(h,z,c,y)$ for interior forbidden blocks, and clean edges exterior, crossing and interior respectively. For integer coefficients with $\alpha,\beta\ge0$ bound $1_{x\ne0}$ below by
$$\sum_a\alpha_a x_a-\sum_{a\ge b}\beta_{ab}x_a(x_b-1_{a=b}).$$
Normalize the coefficients by the maximum of their proposed denominator and the maximum of the numerator over $0\le h\le j$, $0\le z\le\binom{t-j}2$, $0\le c\le(j-h)(t-j)$, $0\le y\le\binom{j-h}2$. The value at the origin is zero. The checker enumerates the first three coordinates and takes the exact integer maximum of a concave quadratic in the last.

In a positive first moment plant the required blocks and use a lower affine bound $A+Bv'\le\alpha P_H(Q')$ on the remaining exterior, with $A\ge0$, $B\le0$. Convert $v'$ into the mean number of additional exterior forbidden blocks using the same uniformity identity. For a clean six-set, start its constant term with all labeled sixes and their ten subdivisions. The rooted cycle census gives a lower bound for this raw term in each matching type. Deduct at most $D$ duplicate labels (uniform subdivision), and $F_{10}$ spoiled subdivisions, designating one forbidden half in each. For the negative slope use an upper bound on distinct six-set/forbidden-triple incidences with all ten subdivisions included. Every quadratic second-moment charge uses an upper bound for $P_H$ after removing its exterior prescribed blocks.

For two planted events the supporting patterns are two disjoint rooted triples (HH), a six-set and a disjoint rooted triple (JH), two disjoint sixes (JJ) or two sixes sharing a block (W). A forbidden block cannot equal a half of a clean edge. With $p_i=p_i(n)$, use placement factors $p_2,10p_3,100p_4,p_3$, respectively. The ordered HH count is at most $m(m+8)-\lceil9m^2/n\rceil$ by the pair-degree bound. For JH use the raw disjoint incidence above less $D$ times the minimum exterior $v$, also bounded by $(L-D)$ times its maximum. For JJ use the raw ordered disjoint-pair count less $2D$ times the minimum exterior raw count plus $D^2$. It is also bounded by $(L-D)$ times the maximum exterior raw count. For W use the clean upper wedge bounds. The JJ and JH terms allow every subdivision of the distinct sixes so that the conditional profile can be averaged over all ten choices.

Here is the exact conditional profile calculation. Expose the root and at most four disjoint planted triples. For a given matching specify the counts $m_{ij}$ of its edges between or within these groups, and the exposed ends $e_i$ of each group. With $s$ planted triples the number of realizations of the signature on the named vertices is
$$ (3!)^s\big/\left(\prod_i e_i!\prod_{i\le j}m_{ij}!\prod_i2^{m_{ii}}\right).$$
Contract all groups joined by visible matching edges. With $f$ free triples and $e$ exposed ends, the number of completions is $(3f)_{e}(3f-e-1)!!$, interpreted as zero at impossible parity or size. For a selected set of contracted groups and $a$ additional free blocks, multiply $\binom fa$ by the connected completion count inside and the unrestricted completion count outside, then divide by the unrestricted count on the whole graph. The connected count is obtained by subtracting the cases in which the component containing a distinguished group or block has smaller support. Grouping by the original six-set before averaging implements a uniform subdivision, with the displayed signature multiplicities as weights. [Connected matching recurrence](../one-extra/piece-moments/check.py) · [Conditional profiles](forest/component_profiles.py)

For each support pattern, sum the profile costs over all $j$ and allowed placements. To bound this sum over colors, assign coefficients to each internal or between-group edge total and a nonpositive coefficient to each required closure. The edge totals across the color classes are known and every required closure occurs in at least one color. The constant coefficient is set to cover the largest residual over every individual matching signature. Summing these inequalities gives the certified cost. The fixed-point coefficients of the upper charge are rounded up and those of the raw first-moment subtraction down. [Exact profile pricing](forest/verify.py)

## Replay and conclusion

Run the following from the repository root with Python 3.10 or later and a C++20 compiler supporting signed 128-bit integers and the undefined-behavior sanitizer.

```sh
python3 cases/two-triple-cuts/forest/verify.py
```

The replay rebuilds the rooted-triple avoidance tables, checks the 82 long-component price systems, and covers $532\le m\le1596$ and every feasible $D,X$ in that interval. The short-cut recurrence uses outward rounding in units of $10^{-12}$. The final inequality is $P_{\rm short}-$ (long-component upper charge) $\ge10^{-5}$. This yields the asserted count of winning layouts and the upper bound of 38. Together with the previously verified cases it settles every order from K53 onward. [Interval checker](forest/check.cpp) · [Results by order](../../README.md)
