# K15 deletions when twelve other colors commute with one color

Take a minimum proper coloring of K16 and regard each color as the involution that exchanges the endpoints of its eight edges. **If one color commutes with at least twelve of the other fourteen, every prescribed K15 deletion has wild number ten.** Equivalently, the distinguished color forms four alternating four-cycles with each of at least twelve other colors. The last two matchings may be arbitrary. This criterion also applies to a completion with no vertex symmetry. The earlier eight-pair theorem handles colorings where every color preserves the pairs. [Eight invariant pairs](README.md)

For every choice of singleton the proof constructs a distribution on partitions into five ordinary triples in which **at least one ticket in 25 wins**. Drawing a tree on each triple uses ten edges. Deleting the singleton preserves connectivity in every color since it has just one incident matching edge. The general lower bound gives equality. [K15 graph reduction](../../k15/endgame/FiveTriples15.lean)

## The two remaining colors

Use the eight edges of the distinguished color as teams. Any other matching commuting with it exchanges teams in pairs, using one of the two bijections of their ports. An edge within a team already belongs to the distinguished color. Conversely, a matching using these bijections commutes with the distinguished color. Its union with the distinguished matching consists of four alternating squares.

Keep twelve such colors. At each team each of its two ports has two edges left, one of each remaining color. Between two different teams the unused edges come in parallel pairs exchanged by the team involution. Represent each unused bijection by one edge. The resulting loopless multigraph on eight teams has degree two everywhere. Its components are cycles, including a doubled edge on two teams.

Fix an order for the two remaining colors. On a cycle let $x_i$ be the number of edges of the first color in its $i$th bijection. Then $x_i+x_{i+1}=2$ at each team. The numbers alternate, so either all are one or the cycle has even length and the numbers alternate between zero and two. This argument holds for any number of teams.

* On a cycle of length at least three with all $x_i=1$, label the port used by the first color on its incoming edge 0 and the outgoing port 1. Reversing the order of traversal when necessary puts the prescribed singleton at port 0. The first matching joins 1 to 0 at each step and its companion joins the remaining ports.
* On an even cycle with alternating full and empty bijections, choose the traversal so the first edge belongs to the first color. Name the ports successively so that all bijections except possibly the last preserve the port label. The final bijection has two possible parities. These choices allow either prescribed port of the starting team to receive label 0.
* A doubled edge gives a four-cycle on the actual ports. The first color uses one bijection and the second uses the other. Label the second team so that the first bijection preserves labels.

Put the singleton's component first, with its team first, then sort the other components by size and mode. The cycle sizes sum to eight. These rules give 29 rooted forms, including the cases where one residual color splits teams on one component and preserves them on another. Checking only two colors globally interchanged by a symmetry would miss those mixed cases.

## The distribution and its verification

For each form the certificate assigns positive integer weights to selected layouts from the existing eight-team library. Given a layout, flip the ports independently in each of the seven nonroot teams. There are 128 tickets per unit of weight. A color fails exactly when it closes the union of two of the six blocks, since the blocks have odd sizes and a disconnected matching has a closed smaller side consisting of two blocks.

For the two residual colors, count each flip on which at least one fails once. Charge the distinguished color separately. For each of the twelve commuting colors, the four bijections in its team matching acquire independent uniform orientations under the seven flips. Even the pair containing the root team has a free flip at its other end. Consequently its weighted cost depends only on the four paired team coordinates. The earlier layout table computes that cost over sixteen orientations. Multiplying by eight converts it to the common ticket count.

Initially two bijections join each pair of teams. Subtract the bijections used on the residual cycles. The twelve other colors occupy the resulting capacities exactly. For signed prices $y_e$, let $E$ be the largest positive excess of any eligible color cost over the sum of its four coordinate prices, or zero if there is no excess. The sum of the twelve costs is at most $12E+\sum_e c_e y_e$, where $c_e$ is the remaining capacity. Adding the distinguished color and the joint residual cost gives at most $24/25$ of the total ticket weight in every rooted form. The union bound gives the result.

Lean's kernel proves the cycle recurrence, the odd-cycle consequence and the weighted existence lemma. Its native evaluator reconstructs the 29 forms, computes the exceptional-color failures at all 128 flips for each selected design, and checks every integer price inequality against the commuting-color table. The normalization from an arbitrary coloring and the price argument are given above. The separate Python replay regenerates the individual matching costs as well. Run `bash verification/graph-bounds.sh k16-two-residual` from the repository root. [Lean audit](ResidualPairs16.lean) · [Price certificates](residual-prices.txt) · [Independent replay](residual_verify.py)
