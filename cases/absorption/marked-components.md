# A random reserved set at K41 and K49

Every minimum proper coloring of K41 has wild number **28**. Every minimum proper coloring of K49 and K50 has wild number **33**. At K41 reserve a random pair $P$, draw its edge, and partition the other 39 vertices into thirteen triples. At K49 reserve a random vertex $x$ and partition the other 48 vertices into sixteen triples. In each triple draw two wild edges. The following lower bounds count layouts in which one final edge from the reserved set connects every color. [Endpoint repair](AbsorbEdge.lean) · [Lower bound and transfer to K50](../../verification/exact/UniversalLower.lean)

| Order | Repairable layouts per million, at least | Worst number of distinct rooted triples |
| ---: | ---: | ---: |
| 41 | 5,933 | 742 |
| 49 | 14,492 | 912 |

The proof samples the reserved set and the free triples together. Prescribing one forbidden triple as a free block then determines the exact mean number of forbidden blocks inside and outside each charged component. Prescribing two gives an upper bound on the mean number of ordered pairs inside. Both calculations use the same finite enumeration. [Exact checker](marked_components.py)

## Which components are charged

Complete the odd coloring by a root $z$. Put $r=n\bmod 3$, $t=(n-r)/3$ and $u=3t$. Let $Z$ mean that none of the free blocks is a forbidden triple, where a triple is forbidden if some color closes it together with $z$. The full family on all $n$ ordinary vertices has $m$ distinct triples and $w=\binom n2$ labels. A free region $Q$ of size $q$ inherits an interval of possible distinct counts. Its avoidance probability has upper and lower affine bounds in that count, as well as uniform bounds. The mean count in the initial free region is $m\binom{n-3}r/\binom nr$, since the reserved points are uniform. This gives the lower bound on $\Pr(Z)$. [Region intervals and recurrence](conditioned.md) · [Pair-incidence refinement](../two-triple-cuts/subdivision-loss.md)

Use the component charges of the pair and singleton arguments. Count each connected component with fewer than $t/2$ free triples once and one with exactly $t/2$ at half weight. This dominates the number of components minus one, since at most one component can have more than half the triples. At an exact half, either its complement is the other half component, or the complement consists of at least two smaller components. For the pair's own color discard the reserved pair, and for the color $zx$ discard the root-singleton edge. Double the charge on that color's outside. All remaining components contain a free triple. On $Z$ omit a one-triple component containing just the root as its marked group. At K49 also omit one containing just $x$ as its marked group. In the latter case count small connected components of its remaining $t-1$ triples as an additional charge. This accounts for the layouts in which the $x$-component is easy to repair but its outside is disconnected. [Pair charging argument](conditioned.md) · [Singleton correction and graph criterion](singleton.md)

For the singleton, an easy color can exclude its $x$-marked block as the final endpoint. Retain the previous bound on a hard far side whose every block is excluded. When that side comprises $j$ blocks, the first must be $x$-marked. After it is exposed, each subsequent block is uniform on the remaining points of the side. On any $3h$ points the pair-degree bound three gives at most $\binom{3h}{2}$ distinct $x$-marked triples. Thus multiply the earlier one-block allowance by $\prod_{h=2}^{j-1}\min(1,3/(3h-2))$. The same argument bounds the chance that all free blocks are excluded. For a pair there is no exclusion allowance.

## Marking blocks before drawing the reserved set

For $s=0,1,2$ fixed disjoint forbidden triples the probability they all appear as free blocks is

$$p_s=\prod_{i=0}^{s-1}\frac{t-i}{\binom{n-3i}{3}}.$$

Condition on this occurrence and on one color. Record its internal matching edges in the groups consisting of $z$ and the $s$ triples. The signature counts edges in each unordered pair of groups, including within a group. All signatures are enumerated by filling those cells with the remaining endpoint capacities. Quantities below are invariant under permutations within a group.

Now draw the $r$ reserved vertices in order. If there are $N$ unused ordinary vertices and $d_i$ exposed ends of each current group, exactly $d_i$ choices join the new vertex to group $i$. The other $N-\sum_i d_i$ choices leave a new exposed end. A previously drawn reserved vertex may itself supply an exposed end. These alternatives recursively give the exact distribution of the reserved group's edges. Contract all already joined groups and remove the permanent isolated group in the special color. Keep the number of exposed ends, the presence of $z$ and the reserved set, and the number of prescribed triples in each contracted group.

The rest of the matching is uniform among completions of its exposed ends onto the unmarked free slots. Each exposed end has a distinct partner there. After placing these partners the other endpoints pair uniformly. For a selected collection of contracted groups with exposed sizes $D$ and $h$ additional free triples, the count of a connected inside is the connected-completion recurrence at $(h,D)$. Multiply by the number of choices of the free blocks and by the unrestricted completions of the remaining groups. Divide by the original completion count. For the singleton correction select disjoint collections for the isolated $x$-triple and the small component of its outside. Their union is the selected interior for the avoidance test. This product counts both connected sides before allowing the rest to pair freely. [Completion recurrence](../one-extra/piece-moments/check.py)

## The first two interior moments

Fix a charged size $j$, including both pieces in a singleton correction. Write $M_j$ for its unconditioned expected charge from the $s=0$ enumeration, summed over the $n$ colors. For $s=1$ the signature is specified by two bits. The root mate may belong to the triple, and its three vertices may contain an internal matching edge. Each bit holds in exactly three colors. Both hold precisely when the triple is closed with the root. Lean proves these statements from the one-factorization axioms. Across all distinct forbidden triples the four populations, in bit order $00,01,10,11$, are $(n-6)m+w,3m-w,3m-w,w$. [Lean proof](PlantedTriples.lean)

Multiply the one-block chart by those populations and $p_1$. Let $I_j,O_j$ be the resulting weighted means with the specified block inside or outside. Conditional on the selected component support and interior, the exterior partition is uniform. With $q=u-3j$, a specified forbidden triple there is a block with probability $1/\binom{q-1}{2}$. Consequently the mean number of exterior forbidden triples, under the normalized charge of size $j$, is $O_j\binom{q-1}{2}/M_j$. Evaluating the upper affine bound at this mean gives the initial charge for exterior avoidance.

For an ordered pair $A,B$ of disjoint forbidden triples, use the two-block chart. Classify a color by the root incidence on $A\cup B$, the number of matching edges inside these six points, and whether it closes one of the two root-fours. For each combination of these three numbers, take the largest chart entry over its signatures with both prescribed triples inside. Over all colors, six have the root incidence and the ordinary internal edges sum to fifteen. At least two colors close a root-four because each triple is forbidden and the same root mate cannot belong to both. For each possible number of closing colors from two to six, distribute the fifteen internal edges among closing colors, nonclosing root-incident colors, and the other colors. A finite recurrence maximizes their sum using only admissible entries. Call the resulting upper bound $U_j$.

The number of ordered disjoint forbidden-triple pairs is at most $N_2=\min(m(m-1),m(m+8)-9m^2/n)$. Indeed the exact count is $m(m-1)-\sum_v d_v^2+\sum_e g_e^2$ for vertex and pair degrees $d_v,g_e$. Their sums are $3m$, and $g_e\le3$. Thus $B_j=p_2N_2U_j$ bounds the weighted second falling factorial moment of the inside hit count. [Disjoint-pair identity and degree estimates](conditioned.md)

If $h$ is that hit count, then $h\le j$. Moreover $(2y+2)h-h(h-1)\le(y+1)(y+2)1_{h>0}$ for every nonnegative integer $y$. This gives an inside-hit mass at least

$$\max\left( I_j/j,\ \frac{(2y+2)I_j-B_j}{(y+1)(y+2)}\right).$$

Multiply this by the uniform lower exterior avoidance probability and subtract it from the initial charge. Independence here is conditional on the selected support and interior. Summing the resulting charges bounds the hard deficiencies on $Z$. Finally subtract half the total charge from the initial lower bound on $\Pr(Z)$, with the stated excluded-side and all-excluded corrections for K49. The endpoint criterion supplies the last wild edge.

## Verification

From the repository root run

```sh
python3 cases/absorption/marked_components.py 41 49
```

The checker enumerates all feasible distinct triple counts, uses the outward-rounded avoidance tables, and sums matching profiles and probabilities as exact fractions. The one-triple signature and the graph repair criterion are formalized in Lean. The matching average and its combination with the avoidance estimates are the written proof and finite certificate above.
