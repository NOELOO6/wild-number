# Common marks and upper level sets for a repair

Fix two colors $c,d$, the smaller original $c$-component support $A$,
the smaller new $d$-component support $B$, and the two ordinary
exchanged points. Count the root in a support when appropriate, and let
$i$ count only the ordinary points of $A\cap B$. For this labeled tuple,
let $F$ bound refinements which connect both old shores of $c$ and
repair $c$. Reversing the exchange yields a second bound $R$ from
$d$. The number of actual transitions on the tuple is at most
$\min(F,R)$.

Record five marks before summing over tuples. These are $i$, the
membership of $c$'s root partner in $B$, the membership of $d$'s
root partner in $A$, and whether the pair of exchanged points includes
either of those root partners. Reversing the exchange preserves $i$
and interchanges the two pairs of color-specific marks.

For a fixed set of marks, each threshold $t$ contributes at most the
smaller of the numbers of tuples with $F\ge t$ and $R\ge t$.
Summing these upper bounds over positive integer thresholds gives an
upper bound for the sum of the actual transitions. Pairing the two
histograms in descending order computes this sum exactly. Unmatched
entries contribute zero. The old minimum of the two total directed sums
bounds this refined sum from above.

## Constructing the marked histograms

In the alternating cycles of $c,d$, mark each $d$-edge according to
whether it lies in $B$. The ordinary cyclic tally by number of marked
edges and number of adjacent marked pairs also retains both neighbors
of the root's $d$-edge. This identifies which of the inside, crossing,
or outside $c$-edges contains the root partner of $d$. Among all
choices of an old $c$-closed support $A$ with the same numbers drawn
from these three classes, the fraction containing this particular
edge is the number drawn from its class divided by the size of the
class. The integer counts agree with the original cyclic tally after
summing out the new marks.

For each moved vertex one distinguishes a same-cell ordinary matching
edge, a crossing ordinary edge, and the singleton edge. The separate
edge through the opposing root's partner identifies whether that
particular endpoint was chosen. For a fixed endpoint of known kind
the existing connected and edge-removal recurrences give the two
counts in its old shore. Their two-shore union gives a single fixed-tip
directed price. The four-cell avoidance bounds apply for every fixed
pair of tips in both directions. In the reverse direction the excluded
rooted triples are relabeled by the fixed transposition, which leaves
the uniform cell estimates valid.

## Independent checks

`check_joint_transfers.py` directly rebuilds layouts at K9 and checks
the three-marks directed table. Its three joint bounds are exactly the
actual counts 24, 62, and 62. `four_cells.py` independently assigns
a membership bit to each edge of both colors and records the four
cell sizes, both color crossing counts and both tips' exact edge
types. On a free alternating square its state is determined by the
numbers of selected edges of each color. These nine free-square
types can be enumerated by their histogram with multinomial weights.
`check_level_transfers.py` compares both directed marginals and the
pointwise, level-set and simple upper bounds across every rooted pair
type at K9 and K15.

For the displayed four-cell probability caps at $751\le m\le775$,
the complete K51 level-set price equals
$1755497428510091855972754126350296904662204091 /
12112120868526325285839190950098867728000000000$, or approximately
0.144937245. All 1,575 rooted two-color types enter the coarse pass.
A type can be skipped in the refined pass once its coarse price is at
most an attained refined price in its root category. This leaves 34
square-root and 245 other types for the full histogram calculation.
The forest source-mass estimate at the endpoint remains below this
transfer price.
