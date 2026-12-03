# Fifteen points

**Ten wild edges suffice whenever the completed K16 coloring has a vertex symmetry group of order divisible by an odd prime.** The prescribed deletion may break the symmetry. A counterexample must extend to a coloring with a symmetry group of order a power of two. [Proof and checked counts](order-three/)

[Four winning deletions per rainbow six, exact partial colorings and fourteen rooted searches](rooted-search/)

[All completions with an order-four symmetry are solved for every deletion](order-four/). In a counterexample every nonidentity symmetry must be an involution and all symmetries commute.

[Every deletion under a four-fixed involution with at least three two-ring color pairs has wild number ten](four-fixed/). The three fixed colors of an arbitrary four-fixed involution also reduce to 22 fixed-deletion or 40 exchanged-deletion frames.

[Every deletion under an involution fixing six vertices has wild number ten](six-fixed/). An explicit coloring requires a partition that breaks the symmetry.

[All five rooted profiles can require a transfer between exterior triples](root-rotations/exterior-transfer.md)

[Four moved vertices can be necessary in all five rooted profiles](root-rotations/four-vertices.md)

[Three-vertex repairs for all five of ariavitt’s rooted examples](root-rotations/)

You can name any nine colors that must stay connected. At least 666 groupings connect those nine and at least five of the other six. [New counting proof](nine-named/)

**Ten wild lines always connect at least fourteen colors.** If a color remains disconnected, it has exactly two pieces. One extra wild line joins them. The open question is whether every coloring already has a choice of ten that connects all fifteen.

| Case or experiment | Conclusion | Evidence |
| --- | --- | --- |
| At most three triples closed with the root by exactly one color | At least 2,475 partitions connect all fifteen colors. | [Fixed-triple bound](pair-cuts/#a-single-remaining-rooted-triple) |
| At least 92 color pairs with the added root on a 4-cycle | At least 1,387 partitions connect all fifteen colors. | [Cycle-type prices](pair-cuts/) |
| At least 84 pairs have the root on a 4-cycle and at least 55 pairs consist entirely of squares | At least 92 partitions connect every color. More generally $36R+5S\ge3299$ suffices for the two counts $R,S$. | [Mixed cycle criterion](pair-cuts/) |
| Every minimum proper coloring | At least 390,724 partitions clear all two-triple cuts. At least 27,810 also leave at most one disconnected color, with an isolated triple. | [Cubic proof and integer certificates](pair-cuts/) |
| At least 76 pairs of colors each form four alternating 4-cycles in the completion | At least 105 ten-edge partitions connect every color. | [Cycle-type criterion](pair-cuts/) |
| Every minimum proper coloring | At least 204,400 of the 1,401,400 partitions into five triples have an edge of every color leaving every triple. A pair of triples can still form a closed cut. | [K15 and all orders n = 6s + 15](../sieve/UniformRootDensity.lean) |
| Every Steiner triple system coloring | The same ten wild edges work after every proper redraw of two prescribed colors. The proof also covers K16 with a Steiner deletion. | [Graph theorem and enumeration](steiner/) |
| Every minimum proper coloring | Five triples can be chosen so every color leaves every triple. Only cuts formed by two whole triples remain. | [General partition theorem](../regrouping/ValidTriples.lean) |
| A two-piece color with 36 possible cross-component swaps | All 36 repair the color and each disconnects another. Two swaps connect all fifteen. | [Drawing, counts and proof](../regrouping/single-swaps.md) |
| Every choice of six passing the seven-point rule | Two partitions of the other nine share no triple and pass both common cut tests. Keeping the six in one tree always works with eleven edges. | [Theorems and proof](exterior/) |
| Any two prescribed points | Both can be included in one triple, with nine different colors between it and a second triple. A specified start can still lose all 280 completions. | [Universal theorem and obstruction](rainbow-rectangle/) |
| A fixed first triple and 140 candidate layouts | Up to seven of 142 other triples may fail the two local tests. Ten edges still work. | [Test, example and end-to-end proof](half-packing/) |
| All 69 lines touching the chosen six | With the original outside lines and nine outside missing colors fixed, at least one of the 2,800 wins. A separate test adds 243,143 other missing-color lists. | [Seven-point results and proofs](seven-point/) |
| The six points of the 19-survivor drawing | At least 19 wins in each of 3,725,456 proper completions. Two other drawings defeat all 2,800 marked groupings and still admit ten wild lines. | [Counts, drawings and proofs](six-point-trap/) |
| Three points passing the quartet test | With the missing colors fixed, ten work for every legal coloring of the other 66 ordinary lines. | [Seven cases and graph proof](three-stars/) |
| Outside both six-color redraw families | All 90 single swaps fail in a concrete drawing. Two swaps work. A four-point pattern also guarantees ten for every legal redraw of 55 lines preserving the missing colors. | [The swaps, the pattern and the proof](vertex-redraw/) |
| Every minimum proper coloring | Wild number 10 or 11 | [Written proof](../../reports/k15-wild-number.pdf) and [Lean counting lemma](Near15.lean) · [End-to-end eleven-line bound](../../verification/graph-bounds/) |
| Any eleven named colors in any coloring | At least 14,126 ten-line groupings connect all eleven. | [Proof and counts](prescribed/) |
| A pattern of 32 specified lines on the completed graph | Any proper coloring of the other 88 lines leaves at least four successful ten-line choices. | [Concrete table and Lean checks](eight-points/) |
| Redraw any six colors in the difficult search example | Ten connect all fifteen on the original fifteen points, for every proper redraw. | [Checked family](../k16/search-redraw/) |
| Redraw any six colors of a round-robin completion | Ten lines connect all fifteen colors after any specified point is deleted. | [Proof and ten-line example](../k16/recoloring/) |
| Eight pairs in the completed coloring | Exchanging all partners preserves the colors, and the eight pair lines have one color. Every deletion admits ten wild lines. | [Three cases and ticket counts](../k16/paired-colors/) |
| Protect any four colors | Ten lines connect at least fourteen colors including all four. A separate cycle test can guarantee all fifteen. | [General result and quick test](protected-colors/) |
| Rearrange any two colors of a sevenfold-symmetric completion | Every possible deletion still admits ten lines, including asymmetric examples. | [Theorem and example](../k16/two-color-switch/) |
| The K17 counting method on K15 | Even four aggregate failure totals can miss whether any grouping works. | [Exact comparison tables](moment-test/) |
| Five specified colors | Every legal choice of the remaining ten colors admits ten wild lines. | [See the five colors](five-colors/) · [Lean](five-colors/Completion.lean) |
| Cyclic colorings | Ten suffice for all 631 labeled starting patterns | [Lean](Cyclic15.lean) and [independent path checks](verify_k15.py) |
| Colorings with a rotation of order five | Ten work in both possible cases, including three five-point rings | [Proof and tables](five.md) · [Lean](Five.lean) |
| Colorings with a rotation of order seven | Ten work for all 797,448 compatible pairs of labeled starters | [Proof and explanation](seven.md) · [Lean](Seven.lean) |
| Colorings from two teams of eight | At least 48 of 1,800 tested arrangements work for every admissible initial choice | [Proof, page 2](../../reports/last-color-k15-k16.pdf) and [Lean counts](Teams.lean) |
| Five teams of three | At least 2,592 groupings work, or at least 1,152 if two colors ignore the teams | [Construction and proof](five-teams.md) · [Lean](FiveTeams.lean) |
| Three teams of five | At least 2,400 different groupings work whenever every color pairs within one team and across the other two | [Construction and proof](three-teams.md) · [Lean](ThreeTeams.lean) |
| Two teams with up to two exceptional colors | Ten work even if the two exceptional colors mix within-team and cross-team lines | [Counting proof](trade.md) · [Lean](Trade.lean) |
| Two teams with three exceptional colors | Ten lines work after any specified deletion, including every one of the 212,976 genuine case-and-root choices. | [Proof](../k16/three-exceptions/#what-if-the-deleted-point-is-chosen-in-advance) · [Lean](../k16/three-exceptions/EveryDeletion.lean) |
| Redraw any five colors of any deletion of a perfect one-factorization | Ten suffice across all 3,155 starting classes, even when the redraw changes which vertices miss these colors. For four colors one layout works for every redraw of that palette. | [Proof and C++ checker](../k16/perfect-redraw/) · [Lean lifting theorem](../k16/perfect-redraw/PaletteCompletion.lean) |
| Deletions of a perfect one-factorization | Ten suffice for all 3,155 catalogue entries, for every deleted point | [Catalogue verification](../k16/Perfect16.lean) |
| Keeping a prescribed first triple | At least 1,824 completions clear the cuts involving that triple. At least twelve ways to split the rest also clear one more cut, leaving two. | [Counting proof](half-splits.md) · [Lean](HalfSplits.lean) |
| Keeping one triple and clearing two of the last three splits | Every eligible first triple has at least four completions with at most one possible bad split. No score cutoff is needed. | [Counting proof](counting/) · [Lean square checks](counting/Squares.lean) |
| Clearing two of the last three splits | A prescribed first triple leaves at most one split to check if at most 63 triples are forbidden, or at most 84 splits are marked. | [Table and proof](two-cuts.md) · [Lean](TwoCuts.lean) |
| A local test on seven points | A score at most 39 guarantees a completion for every legal coloring of the other 99 lines | [Test and verification](endgame/) |
| Starts scoring 40 | 79 of 86 count profiles guarantee a completion, including every start missing a color on the seven points. | [Tests and certificate](endgame/#which-starts-of-score-40-finish) |
| Starts scoring 41 or 42 | Every score-41 start with $j=1$ and every score-42 start with $j=2$ gives a solution on the same seven points. Across the two scores, 59 profiles guarantee the original split and seven more allow regrouping. | [Tests and proof](endgame/#scores-41-and-42) |
| A specific seven-point start scoring 40 | Any legal coloring of the other 99 lines admits a completion with ten wild lines | [21-edge table](endgame/#a-score-of-40-that-always-works) · [Lean check](endgame/Completion.lean) |
| The next score can fail | One score-40 start fails all 280 completions. Exchanging points 3 and 4 gives ten successful wild lines. | [Walkthrough](endgame/#a-score-of-40-that-gets-stuck) · [Lean](endgame/Sharp40.lean) |
| Fixing two triples early | A coloring defeats all 280 completions of one choice, then admits a different grouping | [Example](anchor-obstruction.json) |
| Moving a single wild line at a time | One starting arrangement cannot be repaired while keeping fourteen colors connected at every step | [Lean](LineTrap.lean) and [example](line-trap.json) |
| Changing several lines together | One coloring needs four direct replacements from a start that connects fourteen colors | [Walk through the example](../../examples/four-changes.md) · [Lean proof](FourChanges.lean) |
| Swapping points between groups | In another coloring all single swaps miss, but two successive swaps work | [Lean](HardRepair.lean) and [example](two-swaps.json) |

A failed starting arrangement shows what that repair method can miss. To disprove the ten-line conjecture, a coloring must defeat **every** starting arrangement. [Independent example check](check_example.py) · [Verification instructions](../../verification/)

## Counts for seven published one-swap obstructions

Ariavitt also narrowed the case of exactly twenty singly closed triples. For a residual graph on fourteen vertices whose twelve exterior triples cover precisely thirteen points, a counterexample can have at most two of those points in just one exterior triple. [Thirteen-point support argument and exhaustive checks](https://github.com/ariavitt/wild-number-complete-graphs/blob/7354e1ba90d247faeb9b1cb3f49701f9ce069de3/steiner-distance15.md)

Ariavitt gives seven colorings with a starting partition from which every single swap fails. Enumerating all 1,401,400 unordered partitions of each coloring gives the following counts. The first column of counts requires an edge of every color to leave every triple. The final column also tests all ten pairs of triples, which covers every remaining cut of the five-block graph. Each winning partition yields a choice of ten wild edges connecting all fifteen colors. [Source colorings and starting partitions](https://github.com/ariavitt/wild-number-complete-graphs/blob/886b31cbf10831a803e570a7a3a61b2619350965/one-swap-obstructions.json) · [Enumeration](count-partitions.mjs)

| Source profile | Pass every single-triple cut | Winning partitions |
| ---: | ---: | ---: |
| 0 | 405,799 | 119,906 |
| 1 | 405,119 | 120,631 |
| 2 | 399,960 | 119,008 |
| 4 | 388,670 | 115,119 |
| 8 | 394,322 | 117,807 |
| 9 | 411,756 | 121,993 |
| 10 | 416,879 | 123,610 |

Run `node cases/k15/count-partitions.mjs /path/to/one-swap-obstructions.json` from the repository root with the linked source file. The counts describe those seven colorings. The unrestricted result would require a winning partition for every proper coloring.

[Under an order-eight symmetry, every deletion still works after an arbitrary redraw of any two colors](order-four/#arbitrary-two-color-redraws-of-an-eightfold-coloring).
