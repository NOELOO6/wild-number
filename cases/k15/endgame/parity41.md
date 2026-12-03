# One balanced ordinary double at score 41

**Every admissible seven-point start with $h=2$ and $j=1$ in a minimum proper coloring of K15 gives a ten-edge solution.** The six ordinary points of the start stay together as two triples. Their subdivision may change. The conclusion transfers to K16 with the specified singleton. [Definitions of $h,j$ and the two discard rules](README.md)

The score is $36+2+3=41$. The [price test](Score42.lean) guarantees completion of the given split except in eleven count profiles. In each of the eleven, a failure requires the forty triples meeting a five-point set $S$ oddly. All fifteen colors occur in the seven points. The ordinary double counted by $j$ has two crossing edges. Let $Z$ be the four other exterior points. There is just one surplus mark, which is either even on $S$ or a repeat of an odd mark.

## Classifying the surplus mark

Use the [six kinds of colors and exact cover rows at score 40](parity40.md). Extend D to include a double with two crossing edges. It has the same marks on the nine points as the other D colors. Add a kind H for a root edge and an internal edge in the opposite triple. If $v$ is the exterior partner of the third point of that triple, H has the three marks formed by $v$ with each exterior edge, as well as the complement of the three edges. The H mark formula is the D formula with $v$ in the role of the exterior root partner.

Let $m,e,b$ count exterior mixed edges, exterior $SS$ edges and marked $SSS$ triples for a color. Define slack $L$ as $2-m$ unless the root partner belongs to $S$, in which case $L=-m$. The total slack is zero because ten colors have a partner outside $S$ and there are twenty mixed edges. The deviation $D'$ is $b-e$ minus the baseline 1 for I, $-1$ for F or H, and 0 otherwise. The following facts come from the single-matching check in [Parity41.lean](Parity41.lean). It considers all 126 placements of the five points in the original cut test.

- Slack is at least minus the number of even marks. An H color with no even mark has slack at least two.
- With no even mark and zero slack, deviation is nonnegative. At zero deviation D has two $SS$ edges and a partner in $S$. F has one $SS$ edge, G has none and neither marks an $SSS$ triple. I has $b=e+1$ and C has $b=e$.
- With no even mark and slack one, deviation is at least $-1$. Equality requires G with one mixed and one $SS$ edge and $b=0$.
- For a non-H color with one even mark and zero slack, deviation is at least $-1$. Equality requires D with partner in $Z$, two mixed edges and one $SS$ edge.
- For a non-H color with one even mark and slack $-1$, deviation is nonnegative. Equality requires C or a D color with partner in $Z$ and three mixed edges.

### Both root doubles use crossing edges

Six profiles have counts $(4,3,2,0,2,4,0)$ in order D, I, C, O, F, G, H. The sum of the baselines is one.

If the surplus mark is odd, all slacks are zero and the total deviation is at most zero. Thus all deviations are zero, and the surplus is an $SSS$ repeat. The four D and two F colors already use all ten $SS$ edges. Hence each I marks exactly one $SSS$ triple. Each D marks the complements within $S$ of its two $SS$ edges, so D marks of that type never repeat among themselves. We may erase one I mark to get an exact cover.

If the surplus mark is even, the total deviation is $-1$. Either the exceptional color has zero slack and is the indicated D with two mixed edges, or it has slack $-1$ and is paired with a G of slack one. In the latter case it cannot be C, since four regular D colors, two regular F colors and the exceptional G would use eleven $SS$ edges. This leaves D with three mixed edges. All other colors have zero slack and deviation.

Each of the three cases retains at least three D colors with two $SS$ edges. Normalize two as at score 40. Extend the row list with the I row missing its sole $SSS$ mark, D rows retaining just three odd marks, and the G row with one mixed and one $SS$ edge. The three exact-cover searches in [Parity41.lean](Parity41.lean) refute all cases. The original split therefore finishes.

### One root double uses an internal edge

Five profiles have counts $(4,2,3,0,1,4,1)$. The sum of the baselines is zero. H must have the even mark, since a slack of two cannot be canceled. The single-matching check gives either two mixed edges and one $SS$ edge, or three mixed edges. In either case $b=0$. The total deviation is zero. In the first case every other color has zero slack and deviation. In the second case H has deviation one and slack $-1$. An exceptional G has deviation $-1$ and slack one, and all others have zero slack and deviation.

The point $v$ used in the H formula must be in $Z$, since otherwise its marks with the mixed edges would include at least two even triples. Thus one gets the H rows by removing the fictitious partner from the corresponding exceptional D rows. All four regular D colors have two $SS$ edges. Use root partners 0 through 3 for them. This is compatible with the earlier normalization because point 4 can be the sole unused partner in $S$. Choose the first D partner as 0 and the point paired with 4 by this color as 1. This leaves the exchange of 2 and 3 available.

## Regrouping the six points

Some projected exact covers survive. For every cover, [Repartition41.lean](Repartition41.lean) finds a winning exterior partition among six explicit choices. To see why the test is independent of the precise assignments of the remaining edges, consider one exterior triple $T$ and one color.

- An exterior matching edge crossing between $T$ and its exterior complement rules out every cut considered here for $T$.
- Three exterior matching edges all avoiding $T$ close its exterior complement. A root partner in $T$ together with an internal pair in $T$ closes the root with $T$. Either vetoes this exterior partition.
- If the exterior root partner lies in $T$, no union of $T$ with an inside triple can close. Otherwise, if all three points of $T$ have inside partners, they force one inside triple. If $T$ contains a pair, its remaining point forces one inside vertex, which can be combined with any ordinary matching edge in the six. There are two such edges for D, zero for G and one for I, C, F or H.

Each forced inside triple rules out at most one of the ten splits. Add two more for the root with an inside triple, one per doubled root color. The two inside triples together cannot close since the seven points have at most two edges of each color. These possibilities cover every closed pair of blocks, which is sufficient by the [cut classification](../pair-cuts/#two-types-of-failure). A total below ten therefore guarantees a winning split.

The search branches on an uncovered resource or the compulsory H color. At a full cover it requires at least one of the six exterior partitions to have total below ten. The native Lean checks cover both H cases. This proves existence on the same seven points, allowing a change of split.

## Scope

The Lean certificates check the profiles, local bounds, exact covers and repartition calculation by native evaluation. The interpretation of the rows and charges, the grouping of the cases and the graph implications are written proofs. The resulting score-41 totals are 45 profiles guaranteeing the original split, five more guaranteeing a grouping after a possible change of split, and 25 further profiles for which failure forces parity. The count is up to exchange of A and B.
