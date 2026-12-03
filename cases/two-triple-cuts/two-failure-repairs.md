# Thirty-four wild edges through fourteen Steiner color redraws

Every minimum proper K51 coloring with at most **775 distinct rooted triples** has wild number **34**. In particular, any fourteen Steiner color classes may be properly redrawn. K52 inherits the result if a deletion meets the same condition. The [earlier proof through 750](distinct-repair-cover.md) covers the lower range.

Let $Z$ be the event that a K51 layout has no rooted one-triple or
ordinary two-triple obstruction. For a layout in $Z$, let $Y$ count colored
connected components on at most eight of its seventeen triples. Let $p_k$
be the unnormalized probability of $Z$ and $Y=k$. Suppose that every
layout has a failed color. Then $p_0=0$ and
$$
p_1+\tfrac12p_2
 \ \ge\ \tfrac32\Pr(Z)-\tfrac12\mathbb E[Y1_Z].
$$
A layout with one label has one failed color with exactly two components.
A layout with two labels has either two such failed colors or a single
color with three components. In the latter case the third component
contains at least nine triples. Exactly one component has odd order in
triples, as only the root component can be odd. Consequently the only
sorted triples of orders are $(3,4,10)$ and $(4,4,9)$. Weighting each by
its multinomial number of partitions into sets of blocks and the three
connected pairing counts bounds their combined probability by
$47794400428032/59077645778109959$ after summing over all 51 colors.
The equal four-triple components have symmetry factor two.

## Two colors repaired by the same exchange

Let $A,B$ be their smaller ordinary shores, of sizes $a=3j$, $b=3s$,
with $j\le s$. Their intersection $i$ is a multiple of three since both
shores are unions of the current layout's blocks. Write the four cell
sizes in order $11,10,01,00$ as $i,a-i,b-i,51-a-b+i$. A candidate
exchange joins opposite cells. Its endpoints lie on distinct components
of each color, so the exchange repairs both colors unless some color
has bridge matching edges at both chosen tips.

Write $(x,y)$ for the ordinary bridge-tip counts in the smaller and larger
components of the first color, and $(u,v)$ for the second. To upper bound
the number lost to one color, distribute its two bridge-tip budgets
between the two cells on their respective shores. The loss is bilinear
in the two chosen allocations. Evaluating the four corners of the
allowed rectangle gives its maximum. Subtracting both maxima from the
number of candidates lower bounds the common repairs.

When $i=0$ there are $ab$ candidates. Replace $y$ by $\min(y,b)$ and
$v$ by $\min(v,a)$. On $A$ the sets of tips selected by both bridge
conditions overlap in at least $(x+v-a)_+$ points. On $B$ the analogous
overlap is at least $(u+y-b)_+$. Inclusion and exclusion therefore gives
the stronger lower bound
$$
ab-xy-uv+(x+v-a)_+(u+y-b)_+.
$$
The use of the maximum allowed exterior budgets follows by extending
the two subsets, which can only decrease the number of successful pairs.

## Charging the same spoilage bill

Use the existing shore weights $w_j=1/q_j$ for thresholds
$(372,462,534,588,624,642)$ at $j=3,\ldots,8$. On a one-failure layout
every exchange that repairs the failed color must disconnect a formerly
connected color under the no-winner hypothesis. On a two-failure layout
every *simultaneous* repair must do the same. It pays the sum of the two
weights because the old directed bill ranges over all source colors
with precisely two components. Thus that bill already covers these
exchanges for each source color separately. Its rooted one-triple term
uses a distinct triple once for each source color.

The old single-source deficit in state $(j,x,y)$ is
$\max(0,1-w_j(9j(17-j)-xy))$. Increase it by a nonnegative rational
price. For certain pairs of states also charge a bin indexed by
$(j,s,i)$. When the two ordinary shores are disjoint, retain the two
inner bridge-tip counts in the bin. When $j=s$ those marks are
unordered. The rational table makes the two state deficits, the bin
price and $(w_j+w_s)$ times the common repair bound sum to at least
one half. The checker verifies this for 384,735 supported pairs of
states and overlaps. The single-color census has 362 states of
positive multiplicity.

For an ordered pair of colors, enumerate its closed supports by rooting
the alternating cycles and selecting the prescribed number of edges of
each color. This gives an upper bound for the number of support pairs
with specified $j,s,i$ over all 1,575 rooted types. For a fixed pair of
supports the layout independently partitions the four cells into triples.
The upper avoidance probability for each cell bounds its contribution.
For disjoint ordinary supports the bridge states of the two smaller
components depend on independent partitions. Their individual
probabilities are the connected bridge counts divided by the total
pairing counts on the corresponding sockets. Use the smaller of each
bridge probability and its avoidance cap. The exterior cell contributes
its own avoidance cap. This remains valid if the two small components
both use the root singleton, since the two relevant colors use separate
matching edges there.

The expected added single-state prices, the expected bin prices, and
half the exceptional three-component mass together cost at most
$$
\frac{90275332696437904176301952157}
 {52775995262982196594238281250000}
 <0.001711 .
$$
This is the increment above the established one-failure bill. Together
with the level-set transfer price the required comparison is
$\Pr(Z)/2+(\Pr(Z)-\mathbb E[Y1_Z]/2)>0.146647782654$ for the
listed four-cell avoidance caps at $751\le m\le775$.

The forest replay covered all nine consecutive intervals from 751 through 775. Its lower bound was 0.146650003843 across 39,061 accepted boxes and 117,319 tests, strictly exceeding the combined upper charge. This contradiction supplies a winning layout. Seventeen two-edge trees use 34 edges, which meets the universal lower bound. A Steiner coloring starts at 425 rooted triples and each redrawn class can add at most 25, so fourteen redraws give at most 775. [Hosted forest certificate](https://github.com/NOELOO6/wild-number/actions/runs/47109640148)

For the regional caps used in the transfer calculation, apply order-two inclusion–exclusion to the graph of two-triple obstructions inside each cell, retaining avoidance of rooted triples. The disjoint-edge sum accounts for pairs with four different blocks. The other pairs share one block and number at most half the ordered wedge upper bound. After fixing these three blocks, bound rooted-triple avoidance on their remaining complement. Take the minimum with the original rooted-triple-only upper bound. The reverse exchange fixes its two endpoints before counting, so the inverse image of the original forbidden family is a relabeling with the same regional bounds. [Cell bound recurrence](forest/cell_bounds.cpp) · [Independent cap replay](forest/check_cells.py) · [Level-set transfer calculation](level-transfers.md)

## Replay

Run `python3 two_failure_price.py` from this directory to verify
the rational certificate in `two-failure-prices.json`. The verifier
checks every local inequality with integers and aggregates masses with
exact fractions. `TwoFailureRepairs.lean` proves the component-count
inequality, the exceptional profile classification, the rectangle
maximum lemma and the final numerical premium bound.
