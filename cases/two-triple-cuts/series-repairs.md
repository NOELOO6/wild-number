# Protecting prescribed colors on near-winning layouts

For every minimum proper coloring of K51, there is a 34-edge layout which either connects every color or has exactly one disconnected color with the following properties on that same layout.

* At least **348** ordinary vertex exchanges repair the failed color. Allowing exchanges with the singleton raises this to **384** on K52.
* Choose **any four** of the initially connected colors after seeing the layout. At least **108** ordinary exchanges repair the failed color and keep those four connected.
* Choose **any five** instead. At least **24** ordinary exchanges repair the failed color and keep those five connected.

An exchange can still disconnect a color outside the chosen five. The unrestricted wild numbers of K51 and K52 remain open. The exchange counts above extend the earlier three-color protection argument. [Cross-shore damage calculation](protected-repairs.md)

## Choosing which color can fail

A separate choice of layout lets the user prescribe connected colors before the layout is chosen. At the conjectured budget all colors except possibly one connect, the possible failed color lies outside the prescribed set and an ordinary exchange can repair it. The table gives the largest number of prescribed colors certified by the stated counting budget and the simultaneous lower bound on the number of repair exchanges. Restoring the singleton gives the same conclusion at the even successor of each order.

| Order | Prescribed connected colors | Repair exchanges | Order | Prescribed connected colors | Repair exchanges |
| --- | ---: | ---: | --- | ---: | ---: |
| K19 | 3 | 60 | K35 | 10 | 152 |
| K21 | 0 | 72 | K37 | 6 | 132 |
| K23 | 8 | 88 | K39 | 3 | 176 |
| K25 | 3 | 84 | K41 | 12 | 196 |
| K27 | 0 | 104 | K43 | 8 | 156 |
| K29 | 8 | 124 | K45 | 5 | 216 |
| K31 | 4 | 108 | K47 | 15 | 232 |
| K33 | 1 | 140 | K49 | 11 | 180 |
| | | | K51 | 8 | 252 |

Write Z for the layouts avoiding rooted one-triple cuts. On Z the two-region sieve bounds the expected count Y of remaining smaller closed sides, including their color labels. If Y is zero the layout wins. If Y is one, one color has exactly two connected components. Suppose every qualifying layout of the latter kind lies in an excluded set B and there is no winner. Pointwise on Z, the number 2 is then at most Y plus the indicator of B. It suffices to make the probability of B strictly smaller than twice the certified margin $P(Z)-E[Y1_Z]/2$. The same argument applies to the forest sieve using connected smaller components on a layout avoiding both one- and two-triple cuts. [Kernel counting lemma](ChooseFailure.lean)

For a prescribed color, charge every pairing with exactly two eligible components. For every other color, charge only the two-component pairings below the repair threshold. Both populations follow from the connected pairing and bridge recurrence. Summing over the colors needs no independence. The hosted run replayed the original two-region margins for every admissible rooted-triple count at all seventeen orders, then checked these budgets. In particular a K47 counterexample would have at least sixteen different colors each capable of being the sole failed color on some layout. [All-orders replay](https://github.com/NOELOO6/wild-number/actions/runs/47098159894) · [Pairing calculation](choose_failure.py)

## Five colors chosen after the layout

At K51 the forest sieve over all 425 through 1,275 distinct rooted triples certifies a margin of at least 25,200 per million when counting connected smaller components and avoiding both short cuts. The 36 consecutive bands produced 19,247 accepted boxes and 56,039 root tests. Its final lower bound was 25,200,056,379 trillionths. [Full-range replay](https://github.com/NOELOO6/wild-number/actions/runs/47097673046)

In a connected contracted matching, two nonbridge edges lie in the same series class if removing them both disconnects the graph. A class of size at least two forms a cycle of internally connected pieces. Removing any chosen subset of length $j\ge2$ leaves a cycle on $j$ such pieces, with two distinguished outward sockets per piece. The odd degree of each original block makes the number of blocks in each piece even. Consequently a class contains at most nine edges. The singleton cannot supply an outward socket since its edge is a bridge.

To count marked subsets, start at the piece containing the singleton, choose a direction around the cycle and direct the pair of outward sockets in every piece accordingly. For a piece with $u$ triple blocks and root flag $r$, the two sockets can belong to the same triple in $6u$ ways. The internal degree profile then has $r+1$ blocks of degree one and $u-1$ of degree three. Sockets on distinct triples give $9u(u-1)$ choices, $r$ blocks of degree one, two blocks of degree two and $u-2$ of degree three. Multiply each by its number of internally connected pairings. Allocate the seventeen labeled triples among the ordered pieces, multiply the resulting counts and divide by the two orientations. This counts the pairings together with their marked subsets. Conversely, joining the two sockets between successive connected pieces constructs a single series class containing all marked edges. Other unmarked edges can belong to that class as well.

If $M_j$ is the number of marked subsets and $N_i$ the total number of maximal classes of size $i$ over all connected pairings, then $M_j=\sum_{i=j}^9\binom ijN_i$. Back substitution gives 542,559,535,832,250,791,567,032,320,000 maximal classes of size at least seven. This upper-bounds the count of connected pairings containing such a class.

Exclude those connected colors and the 1,423,448,568,087,681,465,556,402,176,000 connected pairings with at least ten bridges. In every remaining connected color the maximum class size is six. In the cross-shore damage formula replace the old class cap nine by six and the maximum nonbridge partner count eight by five. Thus if $b$ is the number of bridges, $h=17-b$, $k=\max(b-1,5)$ and the smaller shore has $s$ triples, a color spoils at most
$$
\min\left((b-1)^2+\min(6h,h(h+1)),\;
  3sk-\min_{0\le u\le s}\{2(s-u)(k-5)+8\tbinom u2\}\right)
$$
ordinary exchanges between shores. Let D be the maximum of this bound for $1\le b\le9$. On a two-component matching with both shores of at least three triples, require the ordinary repair count R and the singleton-inclusive count T to satisfy $R\ge\max(348,4D+108,5D+24)$ and $T\ge384$. The bridge recurrence counts 944,491,347,880,257,997,869,867,417,600 pairings missing these thresholds.

Multiply the sum of the three exceptional counts by 51 and divide by the 51-double-factorial possible pairings. The result is strictly below twice the forest margin. The exclusion argument supplies one layout meeting all the stated thresholds. Each of the four or five chosen colors can spoil at most D repairs. Lean checks the numerical pairing recurrence by native evaluation and the strict final integer inequality in its kernel. Python also directly enumerates small pairings, deleting pairs of edges to check their actual series classes. [Lean counts and budget](SeriesRepairs.lean) · [Independent cycle census](check_series.py)
