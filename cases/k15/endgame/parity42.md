# Two balanced ordinary doubles at score 42

**Every admissible K15 start with $h=0$ and $j=2$ admits a ten-edge solution with the chosen six points divided into two triples.** The split of the six may change. Here $h$ counts doubled colors incident to the root, and $j$ counts ordinary doubled colors whose four endpoints meet each starting triple twice. [Start and score definitions](README.md#try-the-test)

The price test gives a completion directly or requires the forty triples odd on some exterior five $S$. Only two profiles require that second case. Both have six exterior-root doubles D, two single internal colors I, one single crossing color C and six interior-root singles G, using the [score-41 row types](parity41.md). There are two surplus marks. Write $Z$ for the other four exterior points.

## Exterior counts

For each matching record whether the root partner belongs to $S$, the number of $SZ$ edges, the number of $SS$ edges, and the numbers of $SSS$ and even marks. [Balance42.lean](Balance42.lean) lists the possibilities from the original matching representatives and all choices of $S$. It tries the signatures of the six D colors in nondecreasing order, and likewise within each of the other kinds. Across all colors there must be five root partners in $S$, twenty mixed edges and ten $SS$ edges. All ten $SSS$ marks must occur, and their count plus the number of even marks is at most twelve since all thirty $SZZ$ triples must occur too.

Every compatible list has the following form.

- A regular D has its root partner in $S$, two $SS$ edges and one $ZZ$ edge. An exceptional D has its partner in $Z$, one even mark, and either two or three mixed edges. Its other edges are $SS$.
- I and C have no $SS$ edges or even marks. They have two mixed edges precisely when the root partner belongs to $Z$.
- G marks one $SZZ$ triple. Its two exterior edges are mixed or $SS$.

Let $d$ count exceptional D colors and $k$ count those with three mixed edges. Let $a,b$ count G colors with one and zero mixed edges, respectively. Since each exceptional D uses a surplus mark, $d\le2$. Counting $SS$ edges gives $2(6-d)+(d-k)+a+2b=10$. Among the three I and C colors, $4-d$ have an exterior root partner in $Z$. Counting mixed edges gives $2(4-d)+2d+k+2(6-a-b)+a=20$. Hence $d=2$ and $a+2b=k$. All forty odd marks occur exactly once.

## Regrouping

Normalize the four regular D colors as in the [score-41 proof](parity41.md#regrouping-the-six-points). Use all their exterior edges and root partners and those of the exceptional D colors. For an exceptional color retain its three odd marks. The extra G kind with no mixed edges marks an $SZZ$ triple disjoint from two $SS$ edges. This gives four possible lists of color quotas. Branch over an uncovered resource and check every incident row fitting the remaining resources and quotas.

For every complete cover, one of three exterior partitions admits a winning split of the six inside points. The partition test uses the same cut count as at score 41. No root color has an ordinary inside edge here, so the charge for a root with an inside triple starts at zero. From the exterior data alone, a triple with an internal pair and a free point can close with as many inside triples as there are ordinary inside edges of that color. If the root partner is outside there is one fewer such edge than there are exterior edges. If the root partner is inside there are two fewer.

[Repartition42.lean](Repartition42.lean) checks all four searches and the three partitions using Lean's native evaluator. The signature interpretation, cut counts and symmetry reduction are written arguments. The ordinary replay is `./verification/replay.sh k15`.
