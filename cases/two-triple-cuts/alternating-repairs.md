# Repairing a chosen K51 color while preserving every connected color

Fix **any one color** in a minimum proper coloring of K51. There exists a partition into seventeen triples in which this color has two components on eight and nine triples. **At least 280 distinct ordinary vertex exchanges** connect it while preserving every color that was already connected. In fact, none of these exchanges creates a new closed vertex set in any other color. A closed set here means a union of layout blocks which is also a union of matching edges in the completion, including the singleton when required by parity.

The starting partition can depend on the chosen color. The number of other colors already disconnected at that partition is unrestricted. A separate theorem supplies a layout with at most one failed color and twelve repairs preserving any three other colors. Establishing simultaneous repair at a layout with just one failure would give the unrestricted K51 result. [One-failure theorem](protected-repairs.md)

The smaller component can also be prescribed to have any size from three to eight triples. These are separate existence statements for the same specified color.

| Triples on smaller side | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Guaranteed exchanges preserving all previously connected colors | 151 | 201 | 222 | 256 | 268 | 280 |

## When two cuts can obstruct one exchange

Work with the 51 ordinary vertices and the extra singleton. Let $A$ be the ordinary part of a closed matching support of the chosen color in the old layout, and $B$ a candidate closed matching support of another color in the new layout. Use the smaller side each time and write $a=|A|$, $b=|B|$, $i=|A\cap B|$. A repair crosses $A$. If $B$ is newly a union of blocks, the exchange also crosses $B$. Before the exchange $B$ has exactly two mixed ordinary triples, containing one and two points of $B$. Their exceptional vertices uniquely specify the exchange that can make $B$ a union of blocks.

Let $W(u)=u!/(6^{u/3}(u/3)!)$ when $u$ is a nonnegative multiple of three, and zero otherwise. Define
$$F(j)=W(j)W(a-j)W(b-j)W(51-a-b+j).$$
For these two fixed supports the number of pairs of an old partition and a crossing exchange making the two respective cuts is exactly
$$i(51-a-b+i)F(i-1)+(a-i)(b-i)F(i+1).$$
Indeed the old partition must refine the four cells of $A$ and the inverse image of $B$ under the exchange. The two coefficients count the two possible directions of change in the intersection. Conversely any refinement works. Thus **two supports whose ordinary intersection is a multiple of three cannot obstruct a repair in this way**. This excludes disjoint and nested supports in particular.

## Counting the two matchings jointly

The chosen matching and one other matching alternate on disjoint even cycles. Record their half-lengths, starting with the cycle containing the singleton. These parts are at least two and sum to 26. They classify all pairs up to relabeling fixing the singleton. There are 1,575 such rooted types.

On every cycle label each edge of the first color by a bit indicating membership in its selected support. If $s$ bits are one and $h$ pairs of cyclically adjacent bits are both one, the other color has $h$ edges wholly inside, $2(s-h)$ crossing, and $26-2s+h$ wholly outside. A two-state recurrence appends the bits, counts the closing adjacency, and convolves the counts of separate cycles. It keeps the first two bits on the distinguished cycle since the second color's root edge joins their first-color edges. After fixing membership of that root edge, choose the remaining second-color edges by three binomial coefficients. Removing the singleton gives the ordinary intersection size $i$. Substitution in the four-cell formula gives an exact integer for each pair of side sizes.

For each smaller side size $j$ let $M_j$ be the largest, over the rooted types, of the sum of these incidences over all sizes of $B$. For a fixed coloring and chosen color there are fifty other matchings, so $50M_j$ bounds the number of spoiled candidates over all ordinary layouts. This charge also counts candidates outside the desired two-component layouts and may count one exchange multiple times. Each true obstruction in the desired layouts occurs in the charge. Since seventeen is odd, every nontrivial closed set has a unique smaller side.

## The repair budget

Let $P=51!!$ be the number of socket pairings. For the specified sizes let $Q$ count pairings with two connected shores and $G$ count their ordinary repairs, with multiplicity. The bridge recurrence computes these integers. A uniformly labeled ordinary layout induces a uniform pairing for a fixed color. Thus among the eligible layouts the average number of repairs that survive all charges is at least
$$\frac{G/P-50M_j/W(51)}{Q/P}.$$
For the eight-triple shore, $Q=1407660661785193912044748800000$, $G=899233553040072341238411264000000$, and $M_8=874240342400875784309322547200000000$. The lower bound exceeds 279.60, giving at least 280 exchanges at one layout. The six integer comparisons give the table above. At K52 the same result holds for layouts on any specified 51 old vertices with the restored vertex kept as the singleton. [Bridge recurrence](repair-distribution.md)

Python computes the exact transfer maxima and independently checks the small cases against all K9 partitions and all K15 matching supports. Lean checks the finite averaging implication, recomputes the single-matching bridge budgets, and verifies all six final inequalities. [Alternating-cycle census](cut_transfer.py) · [Small-order cross-check](check_cut_transfer.py) · [Lean budgets](RepairDistribution.lean) · [Hosted enumeration](https://github.com/NOELOO6/wild-number/actions/runs/47088052894)

## Three other open orders

The four-cell formula uses only the uniform triple partition and the two matchings. Replace 51 by the number of ordinary vertices and sum over the corresponding rooted alternating cycle types. The same averaging inequality gives the following simultaneous repairs for every prescribed color. In each row the rooted side has seven triples. Every counted swap connects the prescribed color and introduces no new matching-closed union of blocks in the other colors.

| Order | Triples on the two sides | Rooted types checked | Lower bound on the conditional mean | Guaranteed distinct exchanges |
| --- | --- | ---: | ---: | ---: |
| K33 | 4 and 7 | 176 | 51,706,801 / 55,851,120 | 1 |
| K39 | 6 and 7 | 385 | 109,305,087,991 / 1,748,605,482 | 63 |
| K45 | 7 and 8 | 792 | 132,824,099,091,679 / 846,765,704,304 | 157 |

As at K51 the starting layout may have other disconnected colors. Restoring the singleton transfers these statements to the corresponding even orders. [Complete hosted replay](https://github.com/NOELOO6/wild-number/actions/runs/47089985370)
