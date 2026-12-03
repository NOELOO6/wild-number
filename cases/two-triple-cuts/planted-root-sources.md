# Prescribing a rooted triple at K51

Fix any minimum proper coloring of K51, complete all colors to perfect
matchings using the singleton root, and prescribe any forbidden rooted
triple $T$. Its multiplicity $f$ is the number of colors that close $T$
together with the root. In a uniformly random triple layout **conditional
on containing $T$**, at least **9.1847%** of the layouts have all of
the following properties.

* $T$ is the only ordinary triple closed together with the root.
* In each of its $f$ colors the 16 exterior triples form a connected
  component. These colors have exactly two components.
* In each other color the root and $T$ lie in one component containing
  at least nine triples. Every other component consists of two exterior
  triples.

Join two of the 16 exterior triples when their union closes at least one
color. At least **6.1605%** of the conditional layouts have all the above
properties and this simple graph has only isolated vertices, isolated
edges and two-edge paths. An edge may represent multiple colors. For at least **0.3752%** of all layouts containing $T$, the three component properties hold and the entire exterior obstruction graph consists of **at most two disjoint edges**. This yields a local completion problem on at most nine vertices, for every coloring and every prescribed forbidden triple.

## The conditional probability

Write $H$ for the collection of distinct rooted triples. Let $Q$ be the 48 points outside $T$ and $v=|H\cap\binom Q3|$. Count labels with multiplicity. Each pair of ordinary points occurs in exactly three labels, one from the color of its edge and one from the root-edge color at each point. These are distinct colors. Hence each point occurs in 75 labels and there are 1,275 labels overall. Inclusion and exclusion on the three planted points gives exactly $B=1275-3\cdot75+3\cdot3-f=1059-f$ labels in $Q$. Thus $\lceil B/3\rceil\le v\le B$.

For a $q$-point subset of $Q$, let $a,b$ be the established lower and upper counts of its labels. Its distinct count lies between
$$
\max\left(0,\lceil a/3\rceil,v-B+a,v-\sum_{r=q+1}^{48}\lfloor3(r-1)/2\rfloor\right)
\quad\text{and}\quad
\min\left(\binom q3,b,v-\lceil(B-b)_+/3\rceil\right).
$$
The labels lost on leaving the host bound the number of distinct triples lost in either direction. Removing one vertex from an $r$-point set deletes at most $\lfloor3(r-1)/2\rfloor$ labels, by the pair incidence count. At $q=48$ take the exact count $v$. Over the feasible counts, take the lower and upper uniform avoidance probabilities $L_q,U_q$ from the regional recurrence. Conditional on planting $T$, the probability that it is the only rooted block is at least $L_{48}$.

For a color $d$, record whether it has an internal matching edge in $T$
and whether its root partner belongs to $T$. The four classes $(0,0)$,
$(1,0)$, $(0,1)$ and $(1,1)$ have respective counts $45+f$, $3-f$,
$3-f$ and $f$. In fact the three pairs inside $T$ have distinct colors
and the three edges from the root to $T$ also have distinct colors.

A two-triple component meeting $T$ has the form $T\cup S$ for an exterior
triple $S$. A color of type $(0,0)$ forces $S$ to be the three partners
of $T$. A color of type $(1,0)$ forces one point of $S$ and can use one
of 23 remaining ordinary edges for the other two points. Colors whose
root partner is in $T$ cannot close an ordinary six-set containing $T$.
This gives at most $114-22f$ choices with labels. For each fixed $S$,
its conditional block probability is $1/\binom{47}{2}$. The other 45
points must avoid rooted triples. Thus the cost of forbidding all
two-triple components that meet $T$ is at most
$(114-22f)U_{45}/\binom{47}{2}$.

For an intrinsic color the matching on the 48 exterior points is perfect.
Let $P_k$ be the number of pairings of $3k$ sockets and $C_k$ the
connected number on $k$ degree-three vertices. The unconditional
disconnection probability is $1-C_{16}/P_{16}$. A second upper bound in
a layout with no exterior rooted triple sums
$\binom{16}{k} C_k P_{16-k} U_{48-3k}/P_{16}$ for $k=2,4,6$.
If none of these small components occurs, a disconnected exterior has
two connected eight-triple components. Add
$\binom{16}{8}C_8^2/(2P_{16})$. Use the smaller of these two bounds
for each of the $f$ intrinsic colors.

For each other color, charge every connected component of $j=3,\ldots,8$
triples. The fixed-triple component census distinguishes whether the
component contains $T$. If it does, the remaining $51-3j$ ordinary
points must avoid $H$. If it does not, the remaining $48-3j$ ordinary
points outside both sets must avoid $H$. After fixing the support of
the component and its internal layout, this outside partition is
uniform. Multiply the component rate by the corresponding $U_q$ and
sum over the three nonintrinsic matching types.

Subtract these three charges from $L_{48}$. The minimum of the exact
result over 2,116 pairs $(v,f)$ is
$1147891341480232377383/12497759808709175000000$, attained by
the bounds at $(978,1)$. In a surviving layout every nonintrinsic root
component contains an odd number of triples. It cannot contain one
triple or three through eight triples. It therefore has at least nine.
Any other component is even, has at most eight triples, and must
consist of two triples. The six-set exclusion ensures these components
are exterior, so the root component contains $T$.

## The exterior obstruction graph

On the exterior 48-point set the internal edge count of each perfect
matching is 22, 23 or 24. These 51 counts sum to $\binom{48}{2}=1128$.
Convexity of $\binom{k}{3}$ bounds the number of ordinary six-set
labels in this region by $J=48\binom{22}{3}+3\binom{24}{3}$.
Each has ten subdivisions. Hence there are at most $20J$ oriented
potential edges between triples.

In a $q$-point region a clean triple has at most
$g(q)=\min\{\binom{q-3}{3},\,\min(45,q-3)+3\lfloor(q-4)/2\rfloor\}$
possible disjoint neighbors. Of the 45 colors with neither an internal
edge nor a root partner in the triple, each determines a neighbor and
the partners of one fixed point are distinct. For each of the three
colors with an internal edge there is one forced point and at most
$\lfloor(q-4)/2\rfloor$ choices for the remaining matched pair.

Let $p_h=\prod_{k=0}^{h-1}(16-k)/\binom{48-3k}{3}$ be the probability
of $h$ specified disjoint exterior triples. For triangles, start with an
oriented edge and extend through the last vertex in the remaining
45-point region. Each triangle has six orders. The cost is at most
$20Jg(45)p_3U_{39}/6$. For four-vertex paths the ordered count is at
most $20Jg(45)g(42)$, and each path has two orders. For three-leaf
stars start with the center and one neighbor, retain the center at
every extension and delete the already selected leaves. The same upper
bound holds for the ordered count, with six orders per star. Together
the latter two costs are at most $(2/3)20Jg(45)g(42)p_4U_{36}$.

Subtracting these additional charges gives a uniform minimum of
$31567362638737461976981/512408152157076175000000$ at $(904,1)$. Without
a triangle, a four-vertex path or a three-leaf star, each two-edge path
is an entire connected component. Every component without a two-edge
path is an isolated vertex or a single edge.

## A matching of at most two exterior pairs

It suffices to exclude a wedge (two distinct incident edges) and three pairwise disjoint edges. To count the latter, take $q=48,42,36$ in succession. In a $q$-point region each color has between $q-26$ and $q/2$ internal matching edges, and their sum over the 51 colors is $\binom q2$. Convexity bounds the sum of third binomial coefficients by $J_q$, obtained by filling the counts to the upper endpoint one at a time. Each labeled closed six-set has ten subdivisions.

Let $h_q$ be the lower bound on distinct forbidden triples in this region. For each such triple $A$ at least $[51-3(52-q)]_+$ colors match all its points into the region. Each extends $A$ to a closed six-set. If $A$ contains a matching edge, extend its four occupied points by one more internal matching edge. There are at least $q-26$ internal edges, enough at all three sizes. The subdivision containing $A$ is unusable. A labeled subdivision is charged at most twice. Consequently there are at most
$$B_q=10J_q-\lceil h_q[51-3(52-q)]_+/2\rceil$$
clean labeled subdivisions. Write $p_j(q)$ for the probability that $j$ specified disjoint triples occur as blocks of a partition of $q$ points. After exposing each chosen edge the remaining layout is uniform. The cost of three disjoint edges is bounded by
$$U_{30}\prod_{q\in\{48,42,36\}} B_q p_2(q)/6.$$
The six orders of a matching give the denominator.

An exterior edge is high if some closing color has an internal edge in each triple. Otherwise every closing color is transversal. Each labeled six-set has four transversal subdivisions, so at most $4J_{48}$ edges are low. After an oriented first edge, a potential third block disjoint from its two endpoints has at most $g(45)=102$ choices adjacent to the center. When the first edge is high, its internal-edge color sends the center's third point into the first leaf, which is unavailable. Only two internal-edge colors can generate another neighbor. The bound falls to $42+2\cdot20=82$. Since a wedge has two leaf orders, its cost is at most
$$[82B_{48}+20\min(B_{48},4J_{48})]p_3(48)U_{39}.$$
The wedge and disjoint-edge charges subtracted from the component bound leave at least $396983314766967071384653/105787489477589920000000000$, with the minimum at $(904,1)$.

Choose one exterior block from each obstruction edge. Merging those blocks with $T$ connects every color. Indeed, the resulting block meets both components of each intrinsic color when at least one exterior block is included, and hits the root component and every small component of every other color. With no obstruction edge, include an arbitrary exterior block. One may always pad to three merged blocks. Keep the remaining fourteen exterior triples fixed. On the nine merged vertices there are 280 partitions into three triples. Any subdivision reconnecting all colors proves the 34-edge bound. A counterexample must obstruct every one of these 280 choices for every permissible choice of endpoints. No verified argument yet excludes that outcome.

## Which exchanges repair the intrinsic colors

For $u\in T$ and $v$ outside, the $f$ intrinsic colors have distinct
root partners in $T$. Every intrinsic color whose root partner differs
from $u$ repairs automatically because the selected edge at $u$ is a
loop in its contracted component. For the possible color with root
partner $u$, the exchange repairs it exactly when the matching edge
selected by $v$ is a nonbridge in its connected exterior. Consequently the
number repairing all intrinsic colors is exactly $144-\sum_c b_c$,
where $b_c$ counts exterior ordinary tips on bridges of color $c$.

If an additional color has exactly two components, restrict $v$ to its
component opposite $T$. In a row $u$ exclude the intrinsic exterior
bridge tips belonging to the possible intrinsic color with root partner
$u$. If this additional color has a bridge at $u$, exclude its own
bridge tips in the opposite component as well. Summing the remaining
positions over the three rows counts simultaneous repairs exactly.
Further colors can become disconnected under an exchange. The exterior
pair components also remain to be handled in the general conjecture.

## Replay

From the repository root use the following commands.

    python3 cases/two-triple-cuts/planted_root_sources.py
    python3 cases/two-triple-cuts/check_planted_roots.py

The first command regenerates all nine regional probability tables with
the incidence checker. Its optional `--tables DIR` accepts existing
`root-N.txt` files from that same incidence run. The proof checks the
fixed-matching component terms against a second recursion which
enumerates closed supports and subtracts the proper component
containing the planted triple. The second command rebuilds small
layouts and both exchanged matchings directly. `PlantedRootRepairs.lean`
proves the repair-row identities, component-size and two-edge-path
classifications, and the final rational comparisons. The probability bounds use the written counting argument and the exact executable checks.
