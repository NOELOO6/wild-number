# One possible failed color at the conjectured budget, for every order

For **every** minimum proper coloring of $K_n$, $n\ge3$, there is a set of $\lfloor4\lceil n/2\rceil/3\rfloor$ wild edges that connects all colors except possibly one. If a color fails, it has **exactly two connected components**. One edge across that cut then connects every color. Whether the cut can always be removed at the original budget remains open.

The following bounds are fractions of all partitions of the indicated shape, in parts per million. Each counted layout also clears every rooted cut formed by a free triple. On the next even graph the omitted vertex can be prescribed as the singleton. At odd orders divisible by three, both sides of any surviving cut contain at least two ordinary triples.

| Odd order | Per million | Odd order | Per million | Odd order | Per million |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 19 | 94,762 | 31 | 86,982 | 43 | 118,344 |
| 21 | 1,673 | 33 | 25,898 | 45 | 80,259 |
| 23 | 160,512 | 35 | 149,252 | 47 | 164,786 |
| 25 | 80,538 | 37 | 102,031 | 49 | 133,204 |
| 27 | 4,775 | 39 | 54,480 | 51 | 100,958 |
| 29 | 147,861 | 41 | 156,430 | | |

The K15 count gives the same conclusion in 20,300 of 1,401,400 layouts. The exact results through K14, at K17–K18 and at every order from K53 complete the range. At K51 a separate count allows both remaining components to be required to contain at least nine ordinary vertices. [K15 proof](../../k15/pair-cuts/root-first.md) · [Results by order](../../../README.md) · [K51 long-component bound](../near-long.md)

## Which closed sets to count

Complete the odd coloring with root $z$. Write $n=2k+1$. Each color pairs $z$ with one ordinary vertex and pairs up the other $2k$ vertices. If $3\mid n$ partition the ordinary vertices into triples. Otherwise choose one ordinary block of size $a=3+(n\bmod3)$ and partition the rest into triples. Put $a=0$ in the all-triple case and $t=(n-a)/3$. Draw a tree within each block. This costs exactly the conjectured budget. Deleting the leaf $z$ preserves ordinary connectivity in every color. Conversely, applying the odd statement to the deletion of any vertex in an even coloring gives the stated even result.

Mark the triple consisting of a color's root partner and one of its ordinary edges. The resulting family $H$ has $m$ distinct triples among $w=\binom n2$ labels, with multiplicities between one and three. Work on the event $Z$ that none of the $t$ free blocks belongs to $H$. A union of $j$ free triples can be closed by a matching only without $z$ for even $j$, and only with $z$ for odd $j$.

If $a>0$, count every nonempty closed side away from the large block, including the case $j=t$. Each component away from the large block supplies a different side. If $a=0$, count sides with $j\le\lfloor t/2\rfloor$. At most one component contains more triples, so the count still dominates the number of components minus one in that color. Every component meets an ordinary block. On $Z$ the single-triple sides are absent. Let $Y$ count the remaining sides with their colors. Then $Y\le1$ gives the conclusion, and
$$\Pr(Z\text{ and }Y\le1)\ge \Pr(Z)-\tfrac12\mathbb E[Y\,1_Z].$$
[Lean counting and component lemmas](../NearLongComponents.lean) · [Lean bound away from a block](TwoRegions.lean)

## Counting inside and outside together

Fix $j$ in this range and write $s=3j$, $q=n-s$, $b=\lfloor s/2\rfloor$, and $r=j\bmod2$. There are $L=n\binom{k}{b}$ color-labeled closed supports with $s$ ordinary vertices. In odd parity the support also includes the prescribed root partner. For a support $S$, write $h$ and $v$ for the numbers of distinct members of $H$ inside its ordinary vertices and inside their complement. If $W_j=(3j)!/(6^j j!)$, there are $W_j W_{t-j}\binom qa$ layouts realizing a given support. Conditional on realizing it, its two partitions are independent. The $a$ reserved points, if any, are chosen uniformly in the exterior.

Each vertex belongs to $3k$ labels, and each pair to three. Consequently the numbers of labels wholly inside and wholly outside sum to
$$C=w-3ks+3\binom s2.$$
Indeed a triple meeting $S$ in $i$ points contributes $1-i+\binom i2$, which is one for $i=0,3$ and zero otherwise. Removing repeated labels gives $C-(w-m)\le h+v\le C$. In odd parity the $b$ selected ordinary edges each form a different forbidden triple with the selected root partner, so $h\ge b$. For $j=2$, each of the six root partners in the side allows at most two internal ordinary edges of its color, so $h\le12$. [Lean two-region identity](TwoRegions.lean)

Both sums $H_j=\sum_S h$ and $V_j=\sum_S v$ are known. For each distinct triple and color let $u$ say whether the root partner is in that triple, and $i$ whether it contains an ordinary edge of the color. The populations for $(u,i)=(0,0),(0,1),(1,0),(1,1)$ are $(n-6)m+w,3m-w,3m-w,w$. A triple then uses $d=3-u-i$ ordinary matching edges. It contributes $\binom{k-d}{b-d}$ containing supports if $u=0$ or $r=1$, and $\binom{k-d}{b}$ disjoint supports if $u=0$ or $r=0$. Summing gives the two affine functions of $m$ used by the checker. [Matching-signature proof](../../absorption/PlantedTriples.lean)

## Bounds for the avoidance probabilities

Use the existing alternating recurrence for avoiding forbidden triples in a uniform partition. With $a$ points reserved among $q$ points, a specified triple is a block with probability $((q-a)/3)/\binom q3$. After its removal the same $a$ points are still to be reserved among the remaining vertices. This proves the recurrence with any fixed admissible reserve size. The new option also uses both global multiplicity bounds. At every vertex the number of labels lost on passing to distinct triples is at most $w-m$. The deficit from three labels per distinct triple in any vertex or pair is at most $3m-w$. [Existing recurrence derivation](../../absorption/conditioned.md) · [Integer implementation](../../absorption/avoidance.cpp)

One further bound controls the number $D$ of ordered disjoint pairs among $h$ triples on $q\ge6$ vertices. Put $V=\binom q3$, $d=\binom{q-3}3$, $p=q-5$ and $b=\binom{q-4}2$. Then
$$-bh+(d+b)h^2/V\le D\le ph+(d-p)h^2/V.$$
To see this, let $K$ be the symmetric disjointness matrix on the triples. For an $i$-set $U$ put $f_U(T)=1_{U\subseteq T}$. Then $K f_U=\binom{q-3-i}{3-i}\sum_{B\subseteq U}(-1)^{|B|} f_B$. The spans at levels zero through three are nested, since summing one-point extensions recovers a positive multiple of the previous indicator. On the orthogonal complement of the preceding span in each level, symmetry shows that $K$ acts by $(-1)^i\binom{q-3-i}{3-i}$. Split the family indicator into its constant part and its orthogonal complement. The constant part has squared norm $h^2/V$ and the other part has squared norm $h-h^2/V$, giving both inequalities. The recurrence checks the intercept for each trial slope at every possible integer.

For each support, multiply the upper avoidance bounds for $(s,h,0)$ and $(q,v,a)$ and round upward. The prices give slopes $x,y$ for an affine upper bound on that product. The checker takes the largest intercept over all feasible $(h,v)$, then sums the plane using $L,H_j,V_j$. Repeating for every $j$ bounds $\mathbb E[Y\,1_Z]$, while the lower avoidance bound at $(n,m,a)$ gives $\Pr(Z)$. The replay checks every feasible $m$, every order in the table, all outward rounding, and all coefficients with integer arithmetic. The counting and spectral arguments above are written proofs. Lean checks the indicated identities and component comparisons. [Replay and finite prices](verify.py) · [Certificate data](prices.json)

From the repository root run `python3 cases/two-triple-cuts/one-failure/verify.py`. Passing odd orders as arguments restricts the replay to those rows.
