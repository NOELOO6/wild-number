# Protecting three chosen colors on root-clear K15 layouts

Choose up to three colors before drawing the ten wild edges. Every minimum proper coloring of K15 admits the following numbers of partitions into five triples. Each partition connects every chosen color, clears every rooted cut, and connects at least fourteen of the fifteen colors. A remaining failure separates six ordinary vertices from nine. The bounds also hold at K16 for any prescribed singleton, by deleting that vertex to get K15.

| Chosen colors | Guaranteed partitions out of 1,401,400 |
| ---: | ---: |
| 0 | 68,600 |
| 1 | 47,922 |
| 2 | 27,244 |
| 3 | 6,566 |

Lean checks the local subdivision bound, every feasible numerical row, and the final charging implication. The incidence arguments supplying its hypotheses follow below. Run `./verification/graph-bounds.sh k15-named-root`. [Lean certificate](NamedRoot15.lean) · [Cut classification and first three moments](root-first.md)

## Repeated rooted triples improve the third moment

Complete the coloring with a root. Let $H$ be the distinct forbidden rooted triples on the fifteen ordinary vertices, $m=|H|$, and $e=105-m$. A member $T$ of multiplicity $f_T$ loses $a_T=f_T-1$ copies on deduplication. The original 105 labels give vertex degrees 21 and pair degrees 3. Write $g_p$ for the distinct degree of a pair, $d_u=21-e_u$ for that of a vertex, and $P=\sum_p\binom{g_p}{2}$. Thus $3m\le105+P$, $6m\le315+P$, and $2P+315\le9m$. These follow by summing the three pointwise inequalities for $1\le g_p\le3$.

Let $A_2,A_3$ count ordered disjoint pairs and ordered pairwise disjoint triples in $H$. Define $X=\sum_{T\cap U=\varnothing}a_Ta_U$ over ordered pairs. Removing excess copies from both slots of a labeled disjoint pair gives
$$A_2=5250-\sum_T a_T(102-f_T)+X\ge5250-100e+X.$$
For each ordered disjoint $A,B$ count the lost copies inside or disjoint from $A\cup B$, and sum these counts to get $D$. The corresponding raw counts inside and disjoint sum to 24. Writing $M$ for the number of triples with two vertices in $A$ and one in $B$, summed over these ordered pairs, gives $A_3\le22A_2-2M-D$.

Fix a repeated $T$ and let $x_T=\sum_{U\cap T=\varnothing}a_U$. There are $51-f_T$ raw triples outside $T$. Each outside vertex has raw degree $12+j_u$, where $j_u$ counts raw triples on that vertex and two vertices of $T$. Here $\sum j_u=9-3f_T$ and $j_u\le4-f_T$, since each of four possible root partners marks at most one internal edge on a four-set. For $f_T=2$ the sum of $d(d-1)$ over these raw vertex degrees is at most 1,658, and for $f_T=3$ it is 1,584. Balancing the induced raw pair degrees on the 66 pairs gives sums of $g(g-1)$ at least 192 and 180 respectively. Consequently the ordered disjoint-pair count in these twelve points, before the correction for identical triples, is at least $49\cdot48-1658+192=886$ or $48\cdot47-1584+180=852$.

The identical-triple correction is $\sum_U f_U a_U$ over the exterior triples. Removing the excess copies then subtracts at most $2\sum_U a_U(24-f_T-f_U)$, since the raw triples disjoint from both $T,U$ number at most $24-f_T-f_U$. Together the corrections cost at most $42x_T$. We therefore have at least $852-42x_T$ ordered pairs disjoint from $T$, and a further $2(51-f_T-x_T)\ge96-2x_T$ ordered pairs having $T$ in a slot. Every one charges its lost copies to $D$. Summing yields $D\ge948e-44X$.

The mixed-triple count from the earlier proof gives $M\ge13(2P)-\sum_u e_u\sum_A c_u(A)$, where $c_u(A)$ counts pairs in $A$ that form a triple with $u\notin A$. Each of the $d_u$ triples through $u$ has at most two companions on its opposite pair, so $\sum_A c_u(A)\le2d_u$. Defining $Q$ as the minimum sum of fifteen integer squares with sum $3e$, we obtain $M\ge\max(0,26P-126e+2Q)$.

For the number $R$ of partitions avoiding every rooted triple, inclusion-exclusion gives
$$3R\ge 3(1401400-15400m)+310A_2+10M+5D.$$
Inserting the coupled bounds on $A_2,D$ leaves a nonnegative $90X$. The certificate also uses the direct bound $D\ge0$, $A_2\ge\max(0,5250-100e)$.

## Counting a selected palette twice

There are 525 ordinary closed six-set labels $S$, with 35 for each color. Let $h,v$ count members of $H$ inside and disjoint from $S$. Write $s$ for the number of pairs of exterior members meeting in two vertices. We have $h\le12$ because only twelve internal edges besides the three of the label color can yield a rooted triple. Also $v\ge4$ from the four exterior edges of that color and its root partner. Deduplication gives $h+v\le24$. Induced pair degrees on the exterior nine points give $3v-36\le s\le3v$. The six-set admits at most $10-\lceil h/2\rceil$ clean subdivisions. On the nine-set, balancing induced vertex degrees and retaining the exact pair-overlap count gives at most $280-10v+\binom v2-9\binom k2-rk+s$ clean partitions for $3v=9k+r$. Lean verifies their product is at most $2800-76h-86v+(26/3)s$.

A pair of distinct members sharing two vertices has a four-point union $U$. For each color $c$ set $k_c$ equal to its number of ordinary edges inside $U$ plus the indicator that its root partner belongs to $U$. Then $0\le k_c\le2$ and $\sum_c k_c=10$. The number of $c$-labels disjoint from $U$ is $\binom{3+k_c}{3}=1+3k_c+3[k_c=2]$. Summing gives at most 60, so $\sum_S s\le60P$.

For a palette of $b$ chosen colors let $u$ be the sum of $e_x$ at their root partners, and $w$ the sum of $3-g_p$ over their ordinary edges. On all 525 labels, the sums of $h,v$ are $24m-420,96m+420$. On the chosen labels their sums are $b(m+35)+u-4w,b(280+4m)-6(u+w)$. Indeed for one color its seven triples containing the root partner and an ordinary edge are distinct. Another $14-w_c$ triples contain one of its ordinary edges and omit its root partner. Such a triple has five containing six-sets, while an ordinary triple meeting three edges has one. The four corresponding disjoint counts, according as the triple includes the root partner and/or an ordinary edge, are 20, 10, 10 and 4.

On the chosen labels the sum of $s$ is at most
$$bP+\tfrac92\left(189b+\min(105b,P)-\tfrac{11}{2}w-5u\right).$$
To see this, use $1+3k_c+3[k_c=2]\le1+9k_c/2$. Count four-point unions with their multiplicity as pairs of triples. For a root partner $x$, unions in which $x$ is common to the two triples number at most $\tfrac32(2d_x-14)$, by $\binom g2\le3(g-1)/2$. Those in which it belongs to only one number at most $2d_x$. Their sum is $84-5e_x$. For a chosen ordinary edge the number in which both endpoints are common is $\binom{g_p}2$, summing to at most $21b-3w/2$. With one common endpoint and one other endpoint, there are at most $4g_p$ choices, summing to $84b-4w$. For two noncommon endpoints the total is at most $P$ because their edge has a unique color. It is also at most $105b$, since among the at most three possible third vertices of a common pair only one pair can be an edge of a given color.

Finally $u\le\min(3e,14b,e+b(b-1))$. Each rooted triple with $k$ chosen vertices has $k\le1+\binom k2$ and any pair loses at most two copies. Also $w\le\min(3e,14b,e+u)$. Each lost copy comes from a triple of multiplicity at least two. At most one of its three ordinary edge colors has its root partner outside that triple. The other counted edges charge to chosen root partners in the triple. The summed price increases with both $u$ and $w$, so their upper endpoints suffice.

Let $F$ count failed colors on root-clear layouts with every chosen failure counted twice. Every layout excluded from the claimed family contributes at least two. Thus the family has size at least $R-F/2$. Lean checks the bounds for all admissible $m,P$ and each palette size from zero to three.
