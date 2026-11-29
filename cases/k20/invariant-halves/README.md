# Thirteen wild edges with two halves of ten

Every minimum proper coloring of K20 preserving two halves of ten attains wild number **13**, and so does its restriction to K19 after deleting any prescribed vertex. At least a fraction $1307/529200$ of the layouts described below work for all nineteen colors. The same pattern treats arbitrary internal factorizations and arbitrary cross bijections.

Let $r$ be a prescribed vertex of half $A$. Keep $r$ as a singleton, and form a quadruple $Q$ of type $(1,3)$, one triple $L$ of type $(0,3)$, and four triples $P_1,\ldots,P_4$ of type $(2,1)$. The type records the numbers of vertices in $A,B$. Put the vertices uniformly into the slots, keeping $r$ fixed. Drawing a tree on every nonsingleton block uses thirteen edges. It suffices to find a layout in which no matching closes a nonempty proper union of blocks. The singleton is a leaf in each augmented color graph and can then be deleted. [Lower bound and deletion](../../../verification/exact/UniversalLower.lean)

Nine matchings are internal to the two halves and ten go across. A fixed internal color appears as two independent uniform perfect matchings on the ten slots of each half. This remains true with one slot fixed, since every perfect matching has the same number of labelings taking the prescribed vertex to that slot. Of the $945^2$ pairs of matchings, exactly 57,321 close a cut. The failure probability is $2123/33075$.

For a cross matching, each component must have the same number of points in both halves. The deficits of $Q,L$ are two and three, while each of the five other blocks has one more vertex in $A$. Every component therefore contains $Q$ or $L$. A failure has exactly two components, and the side containing $Q$ consists of $Q$ and two of the five positive blocks. These ten events are disjoint. Four sides use four points in each half, and six use five. The failure probability is $4/\binom{10}4+6/\binom{10}5=3/70$.

## A shared failure improves the union bound

Fix one of the nine inside colors. For any cross color, the probability of failing both it and that designated color is at least $4619/5292000$. To prove the bound, let $T$ range over the ten cross sides above. For the inside color use only four possible sides $S$, each consisting of $P_1$ together with one of $L,P_2,P_3,P_4$. No inside matching can close two of those sides because their intersection is the odd triple $P_1$. The forty joint events are therefore disjoint.

Use the cross matching to identify $A$ and $B$ with the same ten points. Relabel so the first-half designated matching consists of $01,23,45,67,89$, with root zero. The transported matching on the other half can be any of the 945 perfect matchings. For a given $T,S$, put $t=|T_A|=|T_B|$, $z=[r\in T]$, $a=|S_A|$, $b=|S_B|$, $x=|T_A\cap S_A|$, and $y=|T_B\cap S_B|$. The inside side omits the root. Let $Z$ be the common cross side, and $K,U$ the closed sets of the two designated matchings of sizes $a,b$. Count the triples $(Z,K,U)$ satisfying
$$|Z|=t,\quad [0\in Z]=z,\quad 0\notin K,\quad |Z\cap K|=x,\quad |Z\cap U|=y.$$
Their number divided by
$$\binom{10}t\binom9{t-z}
\binom{t-z}x\binom{9-t+z}{a-x}
\binom t y\binom{10-t}{b-y}$$
is the joint probability for $T,S$. Indeed the second-half $T$ image is uniform on all $t$-sets and its first-half counterpart is uniform on those with the prescribed root status. Conditional on both being $Z$, the two inside-side images are independently uniform subject to the displayed overlaps.

The checker sums over the forty signatures and every possible second-half matching. On the integer scale 190,512,000 every denominator divides the scale and every matching scores at least 166,284. A separate enumeration counts the 57,321 failing internal pairs from all 63 cuts up to complement. [Lean certificate](Halves20.lean)

Subtract each of the ten joint probabilities once. Whenever the designated inside color fails, each actual cross failure has already been counted a second time. Thus the fraction succeeding is at least
$$1-9\frac{2123}{33075}-10\frac3{70}+10\frac{4619}{5292000}=\frac{1307}{529200}.$$
Run `./verification/graph-bounds.sh invariant-halves` to replay both this certificate and the eight-point-half certificate. The counting-to-graph arguments are given above.
