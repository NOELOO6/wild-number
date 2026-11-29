# Two halves of eight, with any prescribed singleton

Suppose a minimum proper coloring of K16 preserves a division into two sets of eight. Each color pairs within both halves or pairs across them. There are seven colors of the first kind and eight of the second. **For any prescribed vertex there are at least 256 partitions into that singleton and five triples that work for every color.** Drawing two wild edges in each triple proves wild number ten for this coloring and for the K15 coloring obtained by deleting the singleton. The condition on K15 is that its completion by the root has such a division.

Call the half containing the prescribed singleton $A$ and name its vertex $r$. Pick a second point $s$ of $A$ and pair the remaining six points into $P_1,P_2,P_3$. On the other half $B$, choose a two-set $V$ and assign three distinct vertices $y_1,y_2,y_3$ from its complement to the three pairs. The five triples are
$$
\{s\}\cup V,\qquad P_i\cup\{y_i\}\ (1\le i\le3),\qquad
B\setminus(V\cup\{y_1,y_2,y_3\}).
$$
There are $28\cdot120=3360$ distinct layouts for each first-half design. A disconnected matching closes a union of two blocks, with the singleton regarded as a block. Indeed the matching must close an even side of the separation. Choose the side using at most two of the five triples. A single triple requires the singleton, and two triples must omit it.

## Cross colors

For any cross color the matching is a bijection $f:A\to B$. A closed side has equally many points in each half. The only candidate cuts are the mixed triple containing $s$ together with either the singleton or one of the triples based at $P_i$. For the singleton, $V=\{f(r),f(s)\}$. Eight colors exclude at most eight of the 28 choices for $V$.

Fix any other $V$. Only the two colors with $f(s)\in V$ can fail. For each such color the other point of $V$ has a preimage in exactly one $P_i$. Its mate in $P_i$ forces a specific $y_i$ if this cut closes. Exactly 20 of the 120 injections make that choice. Thus at least $(28-8)(120-2\cdot20)=1600$ layouts pass all eight cross colors.

## Inside colors

The seven restrictions to $A$ form a one-factorization of K8. With $r$ labeled zero, the checker enumerates its matchings in the order of the partner of zero. At each step it tries all perfect matchings with that partner and no previously used edge. This gives 6,240 labeled factorizations. It tries the seven choices of $s$ and the fifteen ways of pairing its six remaining vertices.

For a given first-half design and inside color, score the matching in $A$ by the number of the 105 perfect matchings of eight second-half slots that close one of its fifteen candidate cuts simultaneously. Under uniform assignment of the second-half vertices, each matching on those slots is equally likely. Each of the 3,360 layouts has the same number of labeled assignments. For every first-half factorization there is a design for which the seven scores sum to at most 42. Hence at most $3360\cdot42/105=1344$ layouts fail an inside color. At least $1600-1344=256$ remain. This estimate allows arbitrary pairing of the colors of the two internal factorizations and every compatible set of cross bijections.

Lean verifies all internal scores, the cover of the enumerated families by the designs, and the final count. The graph and cut reductions above supply their interpretation. Run `./verification/graph-bounds.sh invariant-halves`. [Lean certificate](Halves16.lean) · [Universal lower bound and transfer](../../../verification/exact/UniversalLower.lean)
