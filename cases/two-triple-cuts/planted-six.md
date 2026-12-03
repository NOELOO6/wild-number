# Six-point completion through a prescribed rooted triple at K51

Fix any minimum proper coloring of K51, complete its color matchings by adding a root, and prescribe a triple T whose union with the root is closed in at least one color. Let f be the number of such colors. One can partition the ordinary vertices into triples and choose a second triple B so that **at least 6−f of the nine exchanges between T and B connect every color that was initially disconnected**. Each initially connected color rules out at most two of these exchanges. Both guarantees refer to the same layout and the same six vertices.

Thus at multiplicity one, choose any two initially connected colors after seeing the layout. Some exchange connects both of them and every initially disconnected color. For multiplicity two or three the guarantee applies to any one chosen connected color. A counterexample at an order-51 deletion with over 775 distinct rooted triples must pass this test for at least 277 different choices of T of multiplicity one. Indeed, among m distinct triples with 1,275 labels, at least 2m−1,275 have a single label. The [earlier full-family proof](two-failure-repairs.md) covers the lower range.

Fusing T and B connects all colors. Its ten three-against-three subdivisions are the original one and the nine exchanges. The outstanding question is whether, for some eligible layout and B, a single subdivision connects the whole palette.

## Counting one additional failed color

Choose a uniformly random layout containing T. Use the [planted source count](planted-root-sources.md) and its notation for the host density and regional avoidance bounds. Require that the other 16 triples avoid every rooted obstruction and that each of the f intrinsic colors has connected exterior. Call this event G. In G, each intrinsic color has just two components.

For a nonintrinsic color, count each connected component of at most eight ordinary triples. Sum these counts **with their color labels** to obtain Y. Since the whole layout has 17 triples there is at most one larger component per color. No nonintrinsic one-triple component occurs on G. For two-triple components meeting T the earlier mixed charge applies. For the remaining two-triple components the upper charge is the clean **labeled** exterior subdivision bound times the probability of its two blocks and rooted avoidance on the remaining 42 points. For components of three through eight triples use the planted component profile, with the outside avoidance factor for each support. All of these are unconditional charges under the initial conditioning on T.

Subtract half this total charge from the lower probability for G. Any layout of G with Y at least two has paid one full unit. The minimum lower bound for G and Y at most one is **3.6336%** over 2,116 exterior densities and multiplicities. On such a layout there is at most one further failed color d. When present it has exactly two components. A triple B in its component opposite T meets one of them and T meets the other. Every intrinsic color meets T and B in opposite components as well. If d is absent any exterior triple suffices. This proves the six-point fusion before imposing any repair requirements.

## Choosing B for simultaneous repairs

Contract each block and retain its matching edges, including parallel edges and loops. Tips of nonbridge edges occur in groups of zero, two or three at any cubic vertex because a nonbridge belongs to a cycle. A loop contributes two tips. Let a *marked incidence* mean one of the following.

* An intrinsic color has a connected exterior and all three edges at an exterior block B are bridges of this color.
* A nonintrinsic color is connected, and all edges incident to T and all edges incident to B are bridges of that color.

Let V count these incidences over all colors and blocks. The additional charge is one quarter of their expected count. Thus the lower probability for G with **2Y+V less than four** is at least the preceding lower bound minus this charge.

When Y is zero, at most three incidences are present, so one can choose an exterior B free of them. When Y is one, at most one incidence is present. Consider the component of d opposite T. Write j for its number of triples and r for its number of root singletons (zero or one). It has (3j+r)/2 edges and j+r vertices, hence at most j+r−1 bridges. At least j+2−r ordinary tips belong to nonbridges. This is at least four: a two-triple component has no root, and an odd component contains at least three triples. The singleton edge is always a bridge. At least two different triples in this component therefore have two or more nonbridge tips. Choose one such B free of marked incidences. If the stronger inequality Y+V less than two holds, at least two choices of B work, whether or not d is present.

Every intrinsic color has a different root partner in T. A tip u other than that root partner belongs to the internal loop and repairs the color for any opposite tip v. In the row of its own root partner, the exchange repairs that color whenever v belongs to a nonbridge in its exterior. For d it suffices that v belongs to a nonbridge on its opposite shore. These statements follow by deleting the two selected matching edges and reconnecting their endpoints across shores. [Exchange criterion and direct checks](planted-root-sources.md#which-exchanges-repair-the-intrinsic-colors)

At least two tips of B are available for d, or all three if d is absent. Each intrinsic color loses at most one tip at B because it has no marked incidence there. Each of the 3−f free rows therefore contributes at least two exchanges and each intrinsic row contributes at least one.

For a color already connected, open the six sockets of T and B. Every component then meets a socket. A split fails precisely when one of its sides is a union of the resulting equivalence classes. Among the 203 set partitions of six sockets, a connected starting split can lose more than two subdivisions only when there is one two-socket class and four singletons. Its two-socket class crosses the starting split, so its connection is the only connection between the original blocks. Each singleton class attaches by a single matching edge. Thus all edges at T and at B are bridges, including a possible direct edge between the two blocks. This is a marked incidence and has been excluded at B. [Lean cut criterion and six-socket census](six-socket-frame.md)

## Paying for the marked incidences

The 16 exterior blocks in each intrinsic color have the uniform pairing distribution on 48 sockets. To count a connected configuration in which a fixed block has three incident bridges, cut the block away. The three sockets order three branches. A branch on a specified set of k cubic vertices has 3k choices for its exposed socket and a connected pairing of one degree-two and k−1 degree-three vertices. Sum over ordered odd positive branch sizes totaling 15 and multiply by the multinomial allocation of vertices. After summing over the choice of B and dividing by all pairings, the expected number of such blocks is 520492843008/15525167464235.

For a connected nonintrinsic color with all tips at T and B on bridges, cut both centers away. Each center has three choices of the socket leading toward the other center. This gives four ordered side branches with one port apiece and a middle piece with two ports. A direct matching edge between the centers is the middle piece with no exterior vertex. Allocate the other 15 triples and the root singleton among the five pieces and count connected pairings within each, treating every port as a labeled leaf. The root partner lies in T exactly when one of the two side branches of T consists solely of the root. A loop in T precludes any such configuration.

For the normalization let P(k) count pairings of k sockets. With no loop in T, the numbers of pairings with the root partner outside or inside T are respectively P(52)−6P(50)+3P(48) and 3(P(50)−P(48)). By relabeling the remaining vertices these are the appropriate conditional pairing laws for each fixed color. Multiplying by the 16 choices of B, the two expected incidences are 134137802041344/153056980514451325 and 824355532800/127306373206727. Their color multiplicities are 45+f and 3−f. The checker also compares this branching count with direct matching enumeration and individual edge deletions.

| Root labels on T | Conditional probability lower bound for the selected layout | Exchanges in one frame repairing all original failures |
| --- | ---: | ---: |
| 1 | 2.3697% | 5 |
| 2 | 1.2186% | 4 |
| 3 | 0.0675% | 3 |

For a singly labeled T, charging half the expected incidences instead gives the stronger Y+V condition on more than 0.1999% of layouts. On each such layout at least two different exterior blocks B meet the same repair and protection bounds.

## A six-point frame on which all ten subdivisions fail

Take two copies of the round-robin factorization of K26 on the 25 residues and a point at infinity. Pair corresponding factors in the two copies and add the 26 cyclic cross matchings. Delete the first point at infinity to get a proper K51 coloring. Its deletion has **1,213 distinct rooted triples**. The five residues H = {0, 5, 10, 15, 20} and the root carry a closed K6 factorization using the five colors in H. Each of the ten triples in H is forbidden. Indeed, there are five root mates and two other matching edges per mate. No triple has two labels, since that would force two colors on the same edge between the two remaining points of the K6.

One can plant T = {0, 5, 10} and choose B = {15, 20, 26} so that the only failed color is 5. Eight of the nine exchanges fix it. Every initially connected color fails on at most two exchanges. Nevertheless every subdivision of the six points has a triple entirely contained in H and therefore fails. This obstruction persists for *every* choice of the exterior blocks. In the exhibited layout exchanging 0 with 22 from a different exterior block connects all 51 colors. Lean checks the failed colors for all ten subdivisions, the invariant cut for arbitrary exterior drawings and the exact wild number 34 for this deletion and its K52 completion. [Coloring, cuts and winning drawing](FivePointSubsystem.lean)

There is a way to exclude this particular obstruction from the selection theorem. Suppose T has one label. The colors of the two edges of T whose root mates lie outside T have distinct root mates. Any closed five-point subsystem together with the root containing T must include both mates, which uniquely determines its other two points. If such a five-set lies in T ∪ B, it must contain all of T. Otherwise it contains B, which is root-clean. The two different eligible exterior blocks provided above are disjoint. At most one can contain both forced mates. Hence one can always select a guarded six-point frame free of this five-point obstruction. A second checked coloring has two eligible exterior blocks and every single swap fails. Rearranging three blocks gives 42 winners. Choosing the starting layout remains important. [Two-block obstruction](two-block-trap.md)

## Nine-point option

The nine-point argument gives at least 36 of its 280 subdivisions free of all single rooted-triple obstructions. A further three specified triples can be forbidden while still leaving at least six candidates. A surviving subdivision can still disconnect a color through the exterior. The separate classification treats the 36 subdivisions using one point of each original block in each new triple. These two counts of 36 measure different things. The nine-point incidence argument and transversal classification were contributed by the collaborating joint_wild agent. [Nine-point incidence proof](nine-root-splits.md) · [Transversal classification](transversal-frames.md)

The small-blocker classification strengthens the nine-point guarantee to all rooted triples and **twelve** additional specified triples. [Finite classification and sharp local example](nine-point-blockers.md)

## Verification

Run the following commands from the repository root.

```sh
python3 cases/two-triple-cuts/planted_bridge_prices.py
python3 cases/two-triple-cuts/planted_root_sources.py
python3 cases/two-triple-cuts/check_six_socket.py
verification/graph-bounds.sh rooted-k51
```

The counting proof uses the exact Python and C++ recurrences. Lean checks the selection inequalities, the component and repair counts used in the comparison, and the deduction for protecting named colors. [Lean lemmas](PlantedSix.lean)
