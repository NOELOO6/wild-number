# Excluding the parity obstruction at score 40

**79 of the 86 admissible count profiles at score 40 guarantee a completion**, up to exchange of A and B. In particular a completion exists if any color is absent on the seven points or at least two of the doubled root colors have an A-to-B edge. The seven profiles left by this test have signatures

    00020130 00021030 10010121 10010220 10011120 20000211 20001210

Use the [score, discard rules and signature convention](README.md#which-starts-of-score-40-finish) on the seven points. Each successful completion gives the conjectured ten wild edges for the original coloring.

## A unique exterior point in five of the seven remaining profiles

In five of the seven signatures above, exactly one doubled root color has an A-to-B edge. If a start of any of these five types fails, its blocked triples contain a relabeling of **entry 68 or entry 88** in the catalogue restricted to size at most forty, with indices starting at zero. This follows by applying every certified price rule to each catalogue entry. [Lean check of both surviving entries](HighDegree40.lean)

Entry 88 consists of all 28 triples through one exterior point $z$. Entry 68 has 26 triples through $z$ and twelve others. In the catalogue labeling $z=8$, the two omitted triples are $\{8,0,1\}$ and $\{8,0,2\}$. In particular, if two triples through $z$ are unblocked, they share a second point. The center is unique: if two points each belonged to at least 26 blocked triples, their union would contain at least $26+26-7=45$ distinct triples, exceeding the score of 40.

This gives a sufficient test using only unblocked triples. For each of the nine possible centers, exhibit either three unblocked triples through that point or two unblocked triples that meet only at that point. The split then admits a completion with ten wild edges. This test applies to K15 with the prescribed root as well as K16.

## Saturation forces two distinguished colors

The price test already settles 69 profiles. Consider a failure in one of the ten remaining with four doubled root colors having an A-to-B edge. Write $x$ for the number of absent colors. It is zero or one. The price test forces forty distinct triples on the nine exterior vertices, all meeting a fixed five $S$ oddly. Write $Z$ for the other four. Every mark occurs exactly once because the sum over colors is forty. Write $SS$ for an exterior edge in $S$, $SZ$ for an edge between the two parts, and similarly for triples.

For one color let $m$ count its exterior $SZ$ edges. If the root partner is exterior and belongs to $S$, each exterior edge together with that partner is a mark, so $m=0$. In all other colors $m\le2$. Indeed there are at most three exterior edges. With three edges the three remaining exterior points are a mark, so the union of the three edges has even intersection with $S$. This rules out three mixed edges.

There are five colors with the root partner in $S$, and twenty $SZ$ edges. Thus the other ten colors have **exactly two** mixed edges each. Write $e$ for the number of $SS$ edges in a color and $b$ for its number of marked $SSS$ triples. The counts for the six kinds of colors are as follows.

| Kind | Root partner | Other edges on the seven | Number of colors | Saturated counts |
| --- | --- | --- | ---: | --- |
| D | Exterior | Two ordinary edges | $2+x$ | Partner in $S$, $e=1$ or $2$, $b=2$ |
| I | Exterior | One within A or B | $4-x$ | $b=e+1$ |
| C | Exterior | One between A and B | $3-x$ | $b=e$ |
| O | Exterior | None | $x$ | Partner in $S$, $b=1$, $e\le1$ |
| F | Interior | One between A and B | $4$ | $e+b=1$ |
| G | Interior | None | $2$ | $e=0$, $b\le1$ |

The quota check counts the fourteen edge types in the ten profiles. For the last column the Lean check applies the original mark test to a representative of each contributing type and all 126 choices of $S$. Permuting the points of A, B and the exterior brings every matching of a given type to its representative.

There are ten $SSS$ marks and ten $SS$ edges. Let $d$ count D colors with $e=1$, let $E$ be the sum of $e$ in O colors, and let $t,u$ count $SSS$ marks in F and G respectively. Summing $b-e$ gives
$$d+2t+u=E\le x.$$
Counting just the $SS$ edges in D, F and O gives
$$2(2+x)-d+4-t+E\le10.$$
Thus $t=u=0$ and $d\le x$. In particular at least two D colors have two $SS$ edges each.

## A necessary exact cover

Each color must use its exterior edges, its exterior root partner if any, and its marked triples. These are 36, 9 and 40 resources respectively. Each resource is used exactly once. The following list of possibilities forgets which interior vertex uses each exterior partner. A solution on the graph would still give a cover by these rows.

For an exterior root partner $r$, list the disjoint exterior edges avoiding $r$. Each such edge makes a mark with $r$. Write $L$ for the other points, excluding $r$ and those edges.

- D has three edges. The remaining mark is $L\cup\{r\}$.
- I has two edges. The partner $v\in L$ of the third point of the internally paired triple makes a mark with either edge. The three points of $L\setminus\{v\}$ make the last mark.
- C has two edges and only the two root marks.
- O has one edge. Divide $L$ into two triples for the two additional marks.

For F and G choose two disjoint $SZ$ edges and a triple of type $SZZ$ disjoint from both. That triple is the only mark. F uses the remaining two points as a third exterior edge. Retain only rows with all marks odd on $S$. This gives 1,590 exterior-root and 720 interior-root rows.

Number $S$ from 0 through 4 and $Z$ from 5 through 8. Choose two D colors with two $SS$ edges as above. Rename their partners 0 and 1. The first color can use $14,23,56$, where $14$ denotes the edge from 1 to 4. The second must pair up $0,2,3,4$ without reusing $23$. Exchanging 2 and 3 if necessary leaves $03,24$. Its remaining edge in $Z$ meets $56$ or avoids it. Permuting within $56$ and within $78$ leaves the options $57,78$.

The replay restricts just these two root partners to their representatives. It chooses an uncovered resource and branches over **every** incident row that fits the remaining resources and quotas. A resource with no possible row refutes that branch. Reaching zero fuel or having no pivot returns an inconclusive result. The recursion refutes both values of $x$. This excludes the ten parity profiles.

## Verification scope

[Parity40.lean](Parity40.lean) checks the profile quotas, saturated counts, arithmetic, row counts and both exhaustive searches. The finite enumerations use Lean's native evaluator. The resource interpretation, symmetry reduction and translation back to graph colorings are the written proof above. Run `./verification/replay.sh k15` from the repository root to include the preceding price and catalogue checks.
