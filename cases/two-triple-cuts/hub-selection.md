# Selecting a nine-point frame at K51

Fix a deletion of any one-factorization of K52. A nine-point frame consists of a nine-point hub, fourteen ordinary triples and the root. A frame is connected if contraction of those blocks and the singleton root connects every color. On a connected frame call a triple of hub points **bad** if separating that triple from the other six disconnects some color.

For every rooted-triple count $425\le m\le1275$, there is a connected nine-point frame with **at most 41 bad triples out of 84**. More precisely, write $P_h$ for the probability that the uniform frame with an $h$-point hub connects every color. The certificate gives $P_6>P_9/2$. Counting selectable six-frames weights a nine-frame by the number of its good triples. The remaining obstruction to a full solution is that its 43 or more good triples might have no perfect matching on the nine points. The existing finite frame census rules out blocking by fewer than 28 bad triples. It raises the threshold to 34 when there is no full socket star.

## Probability identity

Take the six points of a uniform six-frame and join one uniformly selected ordinary triple to form a nine-frame. Equivalently, split a uniformly selected triple $R$ from a uniform nine-frame. Each direction gives the uniform distribution in the other model by symmetry, and coarsening preserves connectivity. Hence
$$
\mathbb E[\#\mathrm{bad}\;1_{\text{nine-frame connected}}] = 84(P_9-P_6).
$$
The strict half-ratio gives the integer bound 41. A ratio strictly above $2/3$ would instead guarantee a successful subdivision. Writing $s$ for the joint probability that a uniform nine-frame is connected and has a full star, the alternative sufficient inequality from the 34-triple threshold is $P_6>25P_9/42+s/14$.

## Coupling the short obstructions

A singleton obstruction $H$ is an ordinary triple isolated with the root in some color. The graph $J$ on ordinary blocks has an edge for a pair of triples whose six points form a closed color set and neither endpoint belongs to $H$. Let $Z_h$ be the probability of avoiding both kinds of obstruction. Write $a$ for a coefficient in $[0,1]$.

Start with the six-hub frame and designate a uniformly random ordinary triple $R$. On the event that all fifteen ordinary triples avoid $H$, the ordinary obstruction graph of the nine-frame is the vertex-induced graph $J-R$. Each forest term supported on $v$ ordinary blocks contributes its usual signed weight times
$$
1-a(1-v/15).
$$
There is one further subtraction, $a\Pr(R\in H,\ Z_9)$. This is at most $a(m/\binom{51}{3})U_6(48)$, where $U_6(48)$ bounds the chance of avoiding all short obstructions in a 48-point region with six reserved hub points. The checker computes this local bound using the root and the order-two forest enclosures.

For completeness, weight the terms of the broken-circuit forest sieve by the displayed factor. For a nonempty graph order the edges and call the greatest edge $e$. No broken circuit contains $e$ under the convention that the greatest edge of a cycle is removed. Adding or removing $e$ therefore pairs the NBC subsets not containing $e$ with those containing it. The signed degree-$d$ truncation error is $(-1)^d$ times the number of NBC $d$-subsets omitting $e$. For a nonempty induced graph $J-R$, select $e$ there and make it greatest in both graphs. Every NBC subset of that graph remains NBC in $J$, since a cycle meeting $R$ still has an edge incident to $R$ after one edge is removed. The empty graph has zero error. The error magnitude therefore decreases under deleting $R$. This proves that odd truncation still lower-bounds the signed difference and even truncation still upper-bounds it. The numerical tree counts use the established K51 forest sieve. Only the root-avoidance weight at each term and the ordinary block counts are changed.

## Long components

On a short-free six-frame, let $N_j$ count color-labeled connected components of $j$ ordinary triples disjoint from the hub. They may include the singleton root. A failure has at least one such component, $3\le j\le15$. If merging $R$ eliminates the failure, it must hit every such component. Consequently
$$
 P_6-aP_9\ \ge\ Z_6-a Z_9-
 \sum_{j=3}^{15}(1-a+aj/15)\mathbb E[N_j\,1_{\text{six-frame short-free}}].
$$
Indeed the six-frame loss is at most the sum of the component counts. Its excess over the nine-frame loss is at most the sum of the hit counts. Take the former bound with weight $1-a$ and the latter with weight $a$.

Regard the six-hub as two marked triples in a fine partition of 17 triples. For $3\le j\le8$, the component charts select the connected $j$-shore. The two marked blocks lie outside it and must avoid every other triple prescribed by a chart. If $k$ unprescribed exterior triples are available, multiply its rate by $\binom{k}{2}/\binom{17}{2}$. Exterior root avoidance then uses a six-point reserve. For $9\le j\le15$ select the complementary shore of $b=17-j$ triples. Its internal pairing is arbitrary and the exterior pairing must be connected. Both marks now belong to this $b$-shore and avoid all chart prescriptions. The exterior has no reserve. The local hazard domain has $j$ and $15-j$ available ordinary blocks in the forward orientation, or $b-2$ and $17-b$ in the reverse orientation. All prices are rational and their intercepts are recomputed across every local matching signature.

## Replay

Run `python3 cases/two-triple-cuts/forest/verify_hubs.py` from a checkout with a C++20 compiler. The proof replay uses the Python standard library and checks the bank of rational planes. SciPy is optional when proposing new planes with `--train`. `python3 cases/two-triple-cuts/check_hub_coupling.py` independently checks the NBC remainder comparison for all 32,768 graphs on six labeled vertices by computing chromatic polynomials from stable partitions. The Lean file certifies the signed-truncation arithmetic, the loss combination and both sufficient numerical thresholds. The counting reduction above and the forest computation provide the comparison of frame probabilities.

The coupled forest and component estimates were developed by the collaborating joint_wild agent. The full replay covered 37 bands from 425 to 1275 and 111,251 root tests. The smallest certified lower margin was 64,666 units of $10^{-12}$.
