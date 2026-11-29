# Three equal teams at the conjectured budget

Suppose the vertices of an odd complete graph split into three equal teams of size $m$. In each color, the team containing the unmatched vertex is matched internally, and the other two teams are matched across. **The wild number is $2m$ for every such minimum proper coloring of $K_{3m}$.** The same value holds on the next even graph whenever one vertex deletion has this structure. No cyclic order or compatibility between the individual matchings is required.

At the six unrestricted open orders in the table, the proof gives the following fractions of winning completions after the seed triples have been prescribed. Each seed triple uses one point from each team. They are disjoint, and no nonempty union of them may be closed for any color, with the unmatched point treated as fixed. **Every** seed choice meeting these conditions works. When $m$ is divisible by three, there are no seeds. The root of the even extension stays untouched.

| Odd order | Edges | Seed triples | Winning completions per million, at least |
| ---: | ---: | ---: | ---: |
| 15 | 10 | 2 | 1,000,000 |
| 21 | 14 | 1 | 113,317 |
| 27 | 18 | 0 | 51,004 |
| 33 | 22 | 2 | 41,845 |
| 39 | 26 | 1 | 248,530 |
| 45 | 30 | 0 | 357,805 |
| 51 | 34 | 2 | 418,627 |

The same construction gives at least 539,791, 606,124, 637,906 and 697,054 winning completions per million at orders 57, 63, 69 and 75. The original small cases cover $m=1,3$. From $3m\ge77$ the unrestricted theorem in Lean gives the same exact wild number. The conditional completion counts here concern the displayed finite range. [Uniform large-order theorem](../sieve/AllLarge.lean) · [Universal lower bound](../../verification/exact/UniversalLower.lean)

## Choosing the seeds

Write $m=3k+r$ with $0\le r\le2$. A transversal triple is closed only if one vertex is unmatched and the other two are partners. Each of the three home teams contributes at most $m^2$ such triples, leaving at least $m^2(m-3)$ clean choices for a first seed.

Fix any clean first seed and suppose $r=2$. There are $(m-1)^3$ possible second seeds. Consider the $m$ colors whose unmatched vertex is on the first team. Exactly one of these colors pairs the two selected vertices on the other teams. Its unmatched vertex differs from the first seed's home vertex, by cleanliness. Among colors with the unmatched point still available, this color retains $m-1$ cross pairs outside the first seed and each other color retains $m-2$. Thus at most $(m-1)(m-2)+1$ second triples are closed in these colors.

For the union of the two triples to close, the second home vertex must be the mate of the first home vertex. The color matching the two original cross vertices allows at most $m-1$ choices of the second cross pair. In each of the other $m-2$ colors with an available home mate, both new cross vertices are forced. This adds at most $2m-3$ choices. Summing over the three home teams leaves at least $(m-1)^3-3m(m-1)>0$ second seeds for $m\ge5$.

## The regular triples

After placing the seeds, draw $k$ rows of each of the three compositions $(2,1,0),(0,2,1),(1,0,2)$. Fill the slots by independent, uniform permutations of the remaining vertices of the three teams. Two edges per row, including every seed, give $2m$ wild edges.

Any component is a union of rows. A disconnected color has a closed side using between one and $\lfloor m/2\rfloor$ rows. Its two cross-team counts must agree because the color matches those teams bijectively. If the side has $u,v,w$ regular rows of the three types and $h$ seed rows, its counts are $2u+w+h,2v+u+h,2w+v+h$. Equality of any two forces $3\mid u+v+w$. In particular every single-row or two-row cut is excluded by the team sizes or the seed condition. At K15 these are all the smaller sides, so every completion wins. There are at least 50 first seeds and four second seeds for each. Each unordered seed pair gives 27 distinct regular completions, because there are $3!^3$ fillings with $2^3$ orders inside the repeated team slots. The resulting **2,700 distinct K15 layouts** recover their seed pair as the only transversal triples. [Lean cut and congruence lemmas](TeamCuts.lean)

## Counting the larger sides

Fix a color of the first home team. Add a stationary vertex and pair it with the unmatched vertex. Record the matching edges among the $r$ selected home points and the stationary vertex, and those between the $r$ selected points on each of the two cross teams. Every home-group color gives one of these partial matching profiles. Each potential edge in either list occurs in exactly one of the $m$ home-group colors.

For a set $I$ of selected seed rows and a choice of regular row counts, let $a,b,c$ be the three counts from the regular rows. Include the stationary vertex if $a+|I|$ is odd. A fixed matching edge crossing the proposed side gives probability zero. Otherwise the selected marked vertices with exterior partners force $d_A,d_B,d_C$ distinct points in the three residual teams. Let $e$ be the number of recorded within-team edges and $f$ the number of recorded cross edges. There are $s=(m+1)/2-(r+1)+e$ unexposed home pairs and $t=m-2r+f$ unexposed cross pairs. For closure, $a-d_A$ must be even and nonnegative and $b-d_B=c-d_C$ must be nonnegative. The probability of closure is then
$$
\frac{\binom{s}{(a-d_A)/2}\binom{t}{b-d_B}}
     {\binom{m-r}{a}\binom{m-r}{b}\binom{m-r}{c}}.
$$
This counts compatible choices of the three residual subsets. Their positions are uniform in each team even when two selected slots share a row. Rotate the team names to handle either of the other home teams.

Sum over $I,u,v,w$, multiplying by $\binom ku\binom kv\binom kw$. For every profile compatible with the seed condition, the checker bounds the resulting cut count by a constant plus a price for each recorded edge. On summing, the constant is charged $m$ times per home team and each edge price once. A union bound leaves the fractions in the table. The Python replay uses exact fractions. Lean checks integer counts of labeled fillings for every profile, the prices and the final arithmetic, using its native evaluator. The seed selection, sampling and graph-to-count arguments are given above. [Lean numerical certificate](TeamPrices.lean) · [Independent arithmetic replay](check.py)

Run `python3 cases/three-teams/check.py` and `./verification/graph-bounds.sh one-extra` from the repository root.
