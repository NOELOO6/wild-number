# Eight invariant pairs at K16

If fifteen perfect matchings of K16 permute a fixed partition into eight pairs, every prescribed singleton extends to a winning partition with five triples. The layout distributions below have success probability at least **1/1000**. This proves wild number ten for the even coloring and its K15 restriction. Together with the two-halves and four-quartet constructions it settles every imprimitive K16 partner group. [Two halves](../invariant-halves/) · [Four quartets](../four-teams/) · [Graph lower bound](../../../verification/exact/UniversalLower.lean)

Call the pairs teams and number them 0 through 7, with the singleton the first point of team zero. A color induces an involution on the teams. A fixed team contributes its single internal edge. Exchanging two teams uses one of their two possible bijections. Every team is fixed by exactly one color, and every pair of teams is exchanged by exactly two colors. Consequently the total number of fixed teams, summed over colors, is eight. The possible nonzero fixed-team counts are $8$, $6+2$, $4+4$, $4+2+2$ and $2+2+2+2$. Recording the fixed-team count of the root's one internal color gives seven profiles.

## Reducing the quotient possibilities

Relabel teams so that the color fixing team zero has a canonical involution of the given type, $p_0$. Designate one other team $j$ it fixes. Two other colors exchange teams $0,j$; record their quotient involutions, allowing a repeat. The remaining relabelings may fix zero and $j$ and commute with $p_0$. The independent replay enumerates all involutions on eight teams and takes one representative of each orbit of the recorded pair under these relabelings. It enforces all used edge, loop and type capacities. This yields 188 rows across the seven profiles.

Eight rows cannot supply an involution with a remaining required fixed count. Of the rest, 174 have a direct price certificate. Each of the other six names a team whose internal color has not yet been recorded. Try every still eligible quotient for this color. These six refinements give 388 rows and all pass. The known quotient colors can be paired with arbitrary compatible port bijections.

## Slot layouts and color prices

A design places all sixteen ports in a singleton and five labeled triples, with the prescribed vertex in the singleton. Independently swap the ports of each of the seven nonroot teams with probability $1/2$. For an exchanged pair of teams its induced bijection on slots is then uniform, including when one of them is the root team. The bijections on disjoint exchanged pairs are independent. For a single color with quotient $p$, the failure probability therefore depends only on the design $D$ and $p$.

Let $c_D(p)$ be sixteen times this probability. Enumerate all orientations of the exchanged team pairs. A lifted perfect matching fails exactly when it closes a union of two layout blocks, since a smaller disconnected side can involve only the singleton and one triple or two triples. The checker tabulates all four- and six-point sets that are unions of matching edges. This computes $c_D(p)$ as an integer between zero and sixteen.

A certificate assigns integer weights $w_D$ to designs and integer prices to 41 coordinates: eight team loops, 28 unordered team pairs and five fixed-count types. Write $Q(p)$ for the coordinates used by a quotient, including its type. After accounting for the recorded colors, the remaining coordinate capacities $a_k$ are exact. Define $v(p)=\sum_D w_D c_D(p)$, and let $E$ be the maximum of zero and $v(p)-\sum_{k\in Q(p)}y_k$ over the eligible remaining quotients, where $y_k$ is the coordinate price. With $s$ recorded colors, the total weighted failure charge is at most
$$\sum_{p\ \mathrm{recorded}}v(p)+\sum_k a_k y_k+(15-s)E.$$
Each row verifies that this is at most $\frac{999}{1000}\,16\sum_D w_D$. Sampling the design with the indicated weights and then sampling the port swaps proves the claim.

Lean recomputes all matching probabilities for 764 quotients on 3,839 designs and verifies all 562 price inequalities. The independent Python replay additionally checks exhaustiveness of the profiles, root relabelings and refinements, and requires every supplied price certificate to be used. Both replays use exact integer arithmetic. [Lean checker](PairPrices16.lean) · [Census and independent replay](verify.py)

From the repository root run `./verification/graph-bounds.sh k16-paired-teams`.

If the team involution is itself a color, twelve further colors preserving the teams suffice. The two residual matchings may be redrawn arbitrarily in a proper coloring. [Two residual colors, all prescribed deletions](two-residual.md)
