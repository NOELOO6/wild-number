# A single remaining ordinary cut on K15

Every minimum proper coloring of K15 admits at least **20,300** partitions into five triples in which all rooted cuts are clear and at least fourteen colors are connected. A disconnected color has precisely two components, of sizes six and nine. Its six-point side is closed by that color alone. At least **354,200** of the 1,401,400 partitions clear all rooted cuts. Both bounds hold on K16 for every prescribed singleton. An earlier count gives 27,810 layouts with the opposite type of possible failure, an isolated triple. [Cut classification and earlier bounds](README.md)

Complete the coloring on sixteen vertices with root $z$. For each color take the seven triples consisting of the partner of $z$ and an ordinary edge of that color. Let $H$ be the set of distinct triples so obtained. The 105 labels have degree 21 at each vertex and degree 3 at each pair. Indeed, a vertex is the root partner in seven labels and occurs as an edge endpoint in fourteen. For a pair, either endpoint can be the root partner, or the pair itself can be the ordinary edge. A triple has multiplicity $1\le f\le3$. Write $m=|H|$, $e=105-m$, and $W=1{,}401{,}400$.

## Avoiding the rooted cuts

Let $A_2,A_3$ count ordered pairs and triples of pairwise disjoint members of $H$. A member of multiplicity $f$ has $105-3(21)+3(3)-f=51-f$ disjoint labels by inclusion-exclusion. The number of ordered disjoint labeled pairs is therefore $5250-\sum f(f-1)$. Removing excess copies deletes at most $2\sum(f-1)(51-f)$ more pairs. Since $102-f\le100$ where $f>1$,
$$A_2\ge L=\max(0,5250-100e).$$

For any six-set the numbers of labels inside it and disjoint from it sum to $105-6(21)+15(3)=24$. For an ordered disjoint pair $A,B$ count the triples with two vertices in $A$ and one in $B$, and sum this number over pairs to get $M$. The reverse orientations contribute another $M$. At least $A,B$ themselves lie inside, giving $A_3\le22A_2-2M$.

To bound $M$, let $e_u$ be the lost degree at vertex $u$ after duplicates are removed, so $\sum e_u=3e$. For $u\notin A$ let $c_u(A)$ count the pairs in $A$ which form a member of $H$ with $u$. At least $21-e_u-9+c_u(A)$ members through $u$ avoid $A$, by inclusion-exclusion at the three pairs from $u$ to $A$. Each contributes $c_u(A)$ to $M$. Using $c^2\ge c$ gives
$$M\ge13\sum_{A,u}c_u(A)-\sum_u e_u\sum_A c_u(A).$$
For a pair of degree $g=3-b$ in $H$, the contribution to the first sum is $g(g-1)\ge6-4b$. The pair deficits sum to $3e$, so the first sum is at least $630-12e$. For fixed $u$ each triple through $u$ accounts for at most two other triples sharing its opposite pair, hence $\sum_A c_u(A)\le42$. Consequently $M\ge J=\max(0,8190-282e)$.

In a uniform partition, successively prescribed disjoint triples occur with conditional probabilities $1/91,1/55,1/28$. The first three terms of inclusion-exclusion bound the number $R$ avoiding $H$ by
$$3R\ge 3(W-15400m)+5(62L+2J).$$
The coefficient of $A_2$ after substitution is positive, which permits using its lower bound.

## Counting ordinary failures on the surviving partitions

There are 525 ordinary closed six-set labels $S$, one for each color and choice of three ordinary edges. Write $h$ for the number of distinct rooted triples inside $S$ and $v$ for the number disjoint from $S$. Then $24-e\le h+v\le24$. Summing over the 525 labels gives
$$H_* = \sum_S h = 24m-420,\qquad V_* = \sum_S v = 120m-H_*.$$

Indeed a triple of multiplicity $f$ meets three root-partner colors and three internal-edge colors, with overlap $f$. A six-set containing it cannot use a root-partner color. In the $3-f$ internal-edge colors five choices of a third pair remain. The other $9+f$ colors each give one six-set. Thus there are $24-4f$ containing labels. Each vertex occurs in 210 labels and each pair in 75, by distinguishing the color of its own edge, the two root-partner colors, and the other twelve colors. Inclusion-exclusion gives $525-3(210)+3(75)-(24-4f)$ disjoint labels. Summing over $H$ proves the two identities.

At most $10-\lceil h/2\rceil$ of the ten subdivisions of $S$ avoid $H$. On the nine exterior points each forbidden triple occurs in ten of the 280 partitions. Two disjoint triples occur together in one partition. If $d_i$ and $g_{ij}$ are the induced vertex and pair degrees, the number of ordered disjoint pairs is
$$v(v-1)-\sum_i d_i(d_i-1)+\sum_{i<j}g_{ij}(g_{ij}-1).$$
With $3v=9k+r$, balancing the vertex degrees gives a lower bound $9k(k-1)+2rk$ for the subtracted sum. The pair degrees are at most three, giving an upper bound $6v$ for the last sum. The second inclusion-exclusion bound therefore leaves at most
$$B(v)=\min\{280,280-10v+\lfloor[v(v-1)-9k(k-1)-2rk+6v]/2\rfloor\}$$
exterior partitions. The contribution of $S$ to the total number $F$ of failed-color incidences on rooted-cut-free partitions is at most $Y(h,v)=(10-\lceil h/2\rceil)B(v)$. Two different closed ordinary pairs for one color would have to be disjoint, since their common triple cannot be closed. Their complement would then be a triple closed with the root. Thus each failed color contributes exactly once.

For each of $(x,y)=(83,52),(85,60)$ take the maximum $I$ of $Y(h,v)+xh+yv$ over $0\le h\le20$, $0\le v\le24$, $24-e\le h+v\le24$. Summing gives $F\le525I-xH_*-yV_*$. At least $R-F/2$ partitions have at most one failed color. Lean evaluates both prices for every $35\le m\le105$, verifies the stated bounds, and proves the last implication. The incidence arguments above supply its hypotheses. [Lean certificate](RootFirst15.lean)
