# Decide a 15-point or 16-point coloring from a seven-point start

**Ten wild lines work whenever the coloring has a start with a score of 39 or less.** A score of 40 can go either way for the chosen start. You can calculate the score by looking at 21 lines on seven points. The other 99 lines may have any colors allowed by the puzzle.

## Try the test

On sixteen points, pick seven points and mark one of them as the root. On fifteen points, first add a sixteenth point. Join it to each old point using the unique color missing there. This new point must be the root. Each color now pairs up all sixteen points.

1. Choose seven points containing the root. Discard this choice if any color has three pairs inside the seven.
2. Split the other six points into two triples, A and B. Discard this split if one color pairs up all four points of either the root with A or the root with B.
3. Look at each color having **two** pairs inside the seven. Count it toward $h$ if one of the pairs touches the root. Count it toward $j$ if its four endpoints include two points of A and two points of B.
4. The score is $36+h+3j$. A score of 39 or less guarantees that this particular start can be finished. A higher score leaves this test inconclusive.

At least 1,540 choices through any specified root pass step 1. Existence of a choice passing all four steps is a separate question. [Seven-point counting proof](../../k16/seven-count.md)

## Why it works

The nine remaining points must be divided into three triples. Once we have five triples, draw two wild lines joining the points of each triple. On sixteen points the root stands alone. On fifteen points omit it. If one color cannot connect the result, it pairs up the root together with one triple, or it pairs up the six points of two triples. To see this, consider the connected pieces after contracting the triples. At least one side of a disconnection uses at most two of the five triples. Parity determines whether that side includes the root. The same disconnected cuts detect failure after deleting the root, whose only ordinary connection for this color was its matching edge.

Call a triple T of the remaining nine blocked for a color when the color pairs up one of the following sets.

| Set | Reason it matters |
| --- | --- |
| The root and T | T would be cut off |
| The other six of the nine | Two of the remaining triples would be cut off together |
| A and T | Two triples would be cut off together |
| B and T | Two triples would be cut off together |

The sets involving only the starting triples have already been checked. A partition of the nine into three unblocked triples therefore works.

Lean now takes such a partition all the way to the original graph statement on both orders. A proper closed side consists of whole odd blocks. The matching makes its size even, so either the side or its complement consists of two of the six blocks. The fifteen possible pairs are exactly the cuts above, including the two fixed root cuts. The union of the two fixed triples would require three pairs of one color on the starting seven. On K15 the proof draws its edges entirely among the ordinary vertices and projects each augmented matching back. [Six-block lemma](../../k16/rainbow-six/SixBlocks.lean) · [Four tests for an exterior triple](../../k16/rainbow-six/EndgameCuts.lean) · [K15 graph theorem](FiveTriples15.lean)

Run `bash verification/graph-bounds.sh rainbow-k16` for the even graph and `bash verification/graph-bounds.sh sieve` for the odd graph. These graph implications use ordinary Lean kernel axioms. Establishing that a suitable partition exists for every input coloring is the separate existence question.

Count a blocked triple once per color that blocks it. This total is exactly the score in step 4. For a single color, write $u$ for its number of blocked triples, $r$ for its number of root pairs inside the seven, $a,b$ for its numbers of pairs inside A and B, and $c$ for its number of A-to-B pairs. Its contribution satisfies $u+2r+c=3+2(a+b)+h+3j$. The finite matching check verifies this identity. Summing over the fifteen colors gives $36+h+3j$ because there are six root pairs, six pairs within the triples, and nine A-to-B pairs. [Lean matching check](../Endgame.lean)

If the score is at most 38, the individual matching checks also give the following limits on the set of distinct blocked triples. The proof assigns prices to the possible types of edges of a matching. Adding the prices over all colors counts each edge of the complete graph once. [Integer prices and certificate checks](../Endgame.lean)

| Count | Upper bound |
| --- | ---: |
| All blocked triples | 38 |
| Blocked triples containing any specified point | 24 |
| Blocked triples meeting any specified four points at least twice | 29 |
| Blocked triples entirely inside any specified seven points | 30 |
| Blocked triples avoiding any specified point | 31 |

There are 84 triples on nine points and 280 ways to divide the points into three triples. A set obeying those five limits cannot hit every division. The Boolean formula asks for precisely such a set hitting them all. Its 36 relabeling conditions are valid because the lexicographically largest labeling of any putative example satisfies all of them. Lean accepts an LRAT certificate that this formula is impossible. [Formula generator](make_formula.py) · [Lean certificate theorem](CertifiedEndgame.lean)

The reduction from the graph to blocked triples, the use of permutations to represent matching types, and the interpretation of the formula are written arguments. Lean checks the matching arithmetic and the exact generated formula. Run `./verification/replay.sh k15` from the repository root.

## Why 39 also works

The fifteen colors together have just 74 possible lists of pair types on the seven points at scores up to 39, after allowing A and B to exchange names. A pair type records how many edges of one color go from the root to A, from the root to B, inside A, between A and B, and inside B. Each of the five numbers is small because the start has at most two pairs per color.

For each such list, twelve rules price the edges after dividing the remaining nine points into two or three groups. Lean checks each rule on an individual matching and on every relevant placement of those groups. Adding the prices across the fifteen colors bounds the number of blocked triples of each kind. The nine-point catalogue below has 43 candidate blockers of size at most 39. For every list of pair types, each of the 43 candidates exceeds at least one of the bounds. Hence every start scoring at most 39 finishes. [Lean case and price checks](Score39.lean) · [Catalogue checker](BlockCatalogue.lean)

To enumerate the lists, choose how many colors of each two-pair type appear. A type can occur at most ten times because the seven points have 21 edges. The five category totals are 3, 3, 3, 9 and 3. After the two-pair colors are chosen, those totals force all the one-pair colors. The rest are absent. The Lean checker considers both orders of A and B. A matching of a given pair type can be put in the listed standard form by permuting within A, within B and on the other nine points. The proof checks the possible matching types and evaluates the integer inequalities directly. The graph-to-cut and relabeling arguments are written here.

## Which starts of score 40 finish?

**79 of the 86 possible count profiles at score 40 guarantee a completion**, up to exchange of A and B. This counts profiles of the 21 edges on the seven points. It gives no probability for a random start. Keep both discard rules at the top of this page.

On the same rooted seven-set, **two different splits with one of the five remaining single-crossing profiles guarantee a completion**. At least one of the two splits works. [Proof and integer certificates](parity40.md#two-narrow-splits-on-the-same-rooted-seven-set-guarantee-ten-wild-edges)

For a quick test, let $w$ count colors with both a root edge and an A-to-B edge within the seven points. A score-40 start finishes if **any** of the following holds.

- Only one doubled color touches the root ($h=1$).
- At most fourteen colors occur on the seven points.
- $w$ is at least two.

For the full test, tabulate the counts of the fourteen types in the order of [Score39.kinds](Score39.lean). Choose the lexicographically smaller row under exchange of A and B. Take the counts at zero-based indices 3, 4, 6, 7, 9, 10, 12 and 13 as decimal digits in that order. If the number is absent from the [seven remaining signatures](parity40.md), the start finishes. The price test settles 69 profiles. An exact cover argument settles ten more. The following paragraphs describe the intermediate price test and its seventeen exceptions.

### What failure would require under the price test

For every exception, $h=4$ and $j=0$. If $w=4$, failure forces the distinct blocked triples to be precisely the forty triples meeting a fixed five-point subset of the nine in an odd number of vertices. There are ten triples wholly in the five and thirty meeting it once. The five is unique, since it consists of the points of degree twelve. The [exact cover proof](parity40.md) excludes this case. If $w=0$ or $w=1$, failure requires a point in at least 26 distinct blocked triples, with one further possibility for $w=0$ alone. In that case the family may be a relabeling of blocker 13 in the filtered catalogue, of size 40 and maximum degree 22.

Consequently **one repeated triple and maximum degree at most 25 suffice at every start of score 40**. Repetition across colors leaves fewer than 40 distinct triples, excluding both size-40 possibilities.

### Certificate

The count profiles record the numbers of colors of each type. The enumeration uses the same capacities and double-color costs as at score 39, with an extra-cost budget of four. For each of the 89 catalogue entries of size at most 40, a weighted sum of its triples is a lower bound on the weight required to contain it. The seventeen price rules use up to five cells on the nine points. Each rule upper-bounds the marked weight by a color-type price plus the prices of the matching edges. The checker tests every assignment of points to cells for each matching type. Summing over colors uses every edge once. Each supplied witness chooses a placement of the blocker in the same cells. A strict excess over the row budget excludes that blocker, since the triple weights are nonnegative. At either surviving catalogue entry of size 40, containment forces equality by the score bound.

[Score40.lean](Score40.lean) rechecks the integer prices, profile counts, placements and obstruction alternatives with Lean's native evaluator. The graph and catalogue interpretations follow the written argument for score 39. For a full replay including the catalogue, run `./verification/replay.sh k15`.

## Scores 41 and 42

**At score 41, every admissible start with $j=1$ gives a solution on the same seven points.** The [exact cover and regrouping proof](parity41.md) settles eleven profiles beyond the price test. At score 41 overall, 45 profiles now guarantee completion of the given split and another five guarantee a grouping of the same six points with a possible change of split. At score 42, [every start with $j=2$](parity42.md) also gives a solution on the same seven points. The table and finer test below describe the price bound alone.

Call a profile **parity constrained** when failure to finish requires all forty triples meeting some five-point set oddly. Let $x$ count the colors absent from the seven points. Keep the two discard rules. The same integer price method gives the following tests up to exchange of A and B.

| Score | Scope | Count profiles | Guaranteed completion | Additional parity-constrained profiles |
| --- | --- | ---: | ---: | ---: |
| 41 | All | 113 | 39 | 36 |
| 42 | $j>0$ | 96 | 14 | 43 |

At score 41 with $j=1$, a completion exists when $x>0$. With $x=0$, any failure requires the parity obstruction. At score 41 with $j=0$, $x\ge3$ guarantees a completion. At score 42, any failure with $j=2$ or with $j=1$ and $x\ge2$ requires the parity obstruction.

For a finer test use `Score42.test` with the score and count profile. Output 2 guarantees completion, 1 imposes the parity constraint and 0 is inconclusive. At a parity-constrained start, fewer than forty distinct marks suffice to guarantee success. [Lean certificate](Score42.lean)

### A single five-point set governs all parity-constrained splits

Fix the seven points and the root. **All failed parity-constrained splits from the score-40, 41 and 42 tests above require the same five points in the exterior.** This couples different splits of the six ordinary points.

The common marks count $30+x-h$, retaining multiplicity across colors. Indeed, the nine colors matching the root to the exterior contribute a mark for every exterior matching edge. A color with $a$ internal edges has $1+a$ exterior edges. The six remaining colors use $6+h$ of the 21 internal edges. This gives $9+21-(6+h)=24-h$ marks. In each of the $6+x$ doubled colors the three exterior edges also mark the triple of remaining vertices by complement. This is distinct from every root mark of that color.

At a failed parity-constrained split of score $s$, select one occurrence of each of the forty required triples. This discards at most $s-40$ common occurrences. Doing this for two splits of scores $s,t$ leaves at least $30+x-h-(s-40)-(t-40)$ common occurrences selected in both. They are distinct triples. If either score is 42 then $h\le3$ by the scope restriction and the score formula. Otherwise $h\le5$. In both cases the lower bound is at least 23. Two different five-point sets have at most 21 odd triples in common. For five-point sets sharing 4, 3, 2 or 1 vertices the intersections have sizes 19, 18, 21 or 12, respectively. This proves uniqueness.

The native Lean checks use the full catalogue through size 42, all placements for the individual matching bounds and the supplied witnesses for the blocker demands. The certificate also checks the intersection bound for every possible second five-point set. The common-mark count and the selection argument above are written proofs.

## A score of 40 that gets stuck

Keep the first two triples as **{1, 2, 3}** and **{4, 5, 6}**. In the example below, all 28 possible triples containing point 15 among the remaining nine points are blocked. Every way of dividing those nine points into triples must use one of the 28. So all 280 ways to finish this start fail.

Exchange points **3 and 4** between the starting triples. One full repair is then

| First triple | Second triple | Third triple | Fourth triple | Fifth triple |
| --- | --- | --- | --- | --- |
| 1, 2, 4 | 3, 5, 6 | 7, 8, 9 | 10, 11, 14 | 12, 13, 15 |

Draw the two consecutive lines in each table cell. Lean checks that all fifteen colors connect after these ten lines are made wild, both on all sixteen points and after deleting point 0. Across all choices of the two starting triples on the same seven points, 211 choices of a complete layout work. The example establishes the sharp cutoff of 39 for a guarantee based only on the score of a **fixed** start. [Complete coloring and results for each start](score40-trap.json) · [Lean checks](Sharp40.lean)

## A score of 40 that always works

Here is a specific seven-point start with root 0, A = {2, 4, 5} and B = {1, 3, 6}. In the table, 3–4 means the line between points 3 and 4. The color names can be changed freely. These 21 lines are the entire hypothesis on the coloring.

| Color | Pairs inside the seven | Color | Pairs inside the seven | Color | Pairs inside the seven |
| ---: | --- | ---: | --- | ---: | --- |
| 1 | 3–4 | 6 | 0–1, 2–5 | 11 | 0–4, 3–5 |
| 2 | 1–6 | 7 | 1–3, 4–6 | 12 | 0–6, 1–2 |
| 3 | 1–4 | 8 | 0–3 | 13 | 2–3 |
| 4 | 0–2 | 9 | 1–5, 2–4 | 14 | 3–6 |
| 5 | 0–5, 2–6 | 10 | 4–5 | 15 | 5–6 |

**Every legal completion of this table admits ten wild lines using these two starting triples.** The fifteen colors contribute exactly 40 occurrences of blocked triples. For these specific pairs, the seven integer price rules in the proof limit how concentrated those occurrences can be. Each of the possible obstructions violates at least one rule. [Matching bounds](../Endgame.lean) · [Lean exclusion of all candidates](Completion.lean)

## How the nine-point catalogue was checked

A **blocker** is a collection of triples that meets every division of the nine points into three triples. Removing redundant triples from a blocker leaves a minimal blocker. Every blocker of size at most 43 contains, up to a permutation of the points, one of the 899 entries below. Each entry hits all 280 divisions and removing any one of its triples spoils that property.

| Number of triples | Catalogue entries |
| ---: | ---: |
| 28 | 1 |
| 29–33 | 0 |
| 34 | 1 |
| 35 | 2 |
| 36 | 0 |
| 37 | 17 |
| 38 | 5 |
| 39 | 17 |
| 40 | 46 |
| 41 | 48 |
| 42 | 148 |
| 43 | 614 |

To check coverage, mark a point belonging to as many triples as possible. The triples using it give an ordinary graph on the other eight points. Each triple belongs to ten divisions, so a blocker needs at least 28 triples and its busiest point belongs to at least ten. The checker builds the possible graphs on eight points by adding a vertex and checking a relabeling certificate for every possible neighborhood.

The remaining triples form a vertex-cover problem. If two disjoint triples on the eight points leave a pair missing from the marked point's graph, at least one of the two triples must be selected. For a selected triple the search spends one unit of its budget. If that triple is excluded, the search must spend one unit for each of its outstanding neighbors. A collection of disjoint requirements gives a lower bound on the remaining budget. The checker also uses the maximum degree of the chosen point. Every accepted leaf either exceeds a bound or contains a displayed blocker under an explicitly checked permutation. The four-point and seven-point caps used here equal the total number of possible triples of the relevant kinds, so they place no extra restriction on the input.

The Lean program checks 12,346 eight-point graph representatives. The search certificate has 643,134 nodes and 42,492 leaves with an explicit contained blocker. Native evaluation is part of the trust base. The correspondence between this search and graph relabelings is explained above. [Lean tree checker](BlockCatalogue.lean) · [Minimality checks](Completion.lean) · [Download the 899 entries](cert43.blocks.gz)

Each downloaded row lists the triples as nine-bit integers. For example, 7 stands for points 0, 1 and 2 because $7=2^0+2^1+2^2$.
