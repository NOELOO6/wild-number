# Excluding the parity obstruction at score 40

**79 of the 86 admissible count profiles at score 40 guarantee a completion**, up to exchange of A and B. In particular a completion exists if any color is absent on the seven points or at least two of the doubled root colors have an A-to-B edge. The seven profiles left by this test have signatures

    00020130 00021030 10010121 10010220 10011120 20000211 20001210

Use the [score, discard rules and signature convention](README.md#which-starts-of-score-40-finish) on the seven points. Each successful completion gives the conjectured ten wild edges for the original coloring.

## A unique exterior point in five of the seven remaining profiles

In five of the seven signatures above, exactly one doubled root color has an A-to-B edge. If a start of any of these five types fails, its blocked triples contain a relabeling of **entry 68 or entry 88** in the catalogue restricted to size at most forty, with indices starting at zero. This follows by applying every certified price rule to each catalogue entry. [Lean check of both surviving entries](HighDegree40.lean)

Entry 88 consists of all 28 triples through one exterior point $z$. Entry 68 has 26 triples through $z$ and twelve others. In the catalogue labeling $z=8$, the two omitted triples are $\{8,0,1\}$ and $\{8,0,2\}$. In particular, if two triples through $z$ are unblocked, they share a second point. The center is unique: if two points each belonged to at least 26 blocked triples, their union would contain at least $26+26-7=45$ distinct triples, exceeding the score of 40.

This gives a sufficient test using only unblocked triples. For each of the nine possible centers, exhibit either three unblocked triples through that point or two unblocked triples that meet only at that point. The split then admits a completion with ten wild edges. This test applies to K15 with the prescribed root as well as K16.

## Two failed splits require different centers and seven common blocked triples

Fix the same seven points and the same root. Suppose two different splits into triples have one of the five profiles above, with a single crossing doubled root color. If both splits fail, let $z$ and $w$ be their unique exterior centers. Then **$z$ and $w$ are different, and all seven triples containing both are blocked for both splits**.

To see why the centers differ, bound the sum of their two marked degrees at a *single* exterior vertex. Choose the first split as $123$ and $456$ with root 0, allowing exchange of the triples to obtain the canonical profile. Each doubled color names an unordered pair of disjoint edges of the seven. Choose six such pairs without reusing an edge, with the counts required by the profile. Each of the nine unused edges has a separate color. Among the 58,968 resulting labeled patterns, 1,296 admit a second split with one of the five profiles. None admits a third.

For each of the fifteen colors, complete its interior edges to a representative perfect matching. Match the free interior vertices to the first available exterior points and pair the remaining exterior points consecutively. Every completion for this individual color is obtained by permuting the nine exterior points. Consequently the number of its marked triples through $z$ depends only on which interior vertex is paired to $z$, or on $z$ being paired outside. Count this number for each of the two splits. Process the fifteen colors in turn, maximizing the sum of these counts while using each of the seven interior partners exactly once. An exterior partner uses no interior position. This permits some choices that cannot be realized simultaneously across colors, giving an upper bound. The maximum over the 1,296 patterns is **49**. A common center would require at least $26+26=52$. [Lean enumeration and partner count](TwoCenters40.lean)

For the seven triples, the two splits share at least 26 marked occurrences, counted with their color. Indeed the [common-mark count](README.md#a-single-five-point-set-governs-all-parity-constrained-splits) is $30+x-h$, with $x=0$ colors absent and $h=4$ doubled colors meeting the root. If the first split contains entry 88, all triples through $z$ are already present. For entry 68, select one marked occurrence of each of its 38 triples. This drops at most two of the 40 occurrences. At least 24 common occurrences are therefore selected. At most 14 occurrences in the second split avoid $w$, since 26 distinct blocked triples contain $w$. Thus at least ten of the selected, distinct triples in entry 68 contain $w$. The three noncentral vertices in its two omitted triples have degrees 5, 8 and 8. The point $w$ cannot be any of them. Every triple through $z$ and $w$ belongs to this copy of entry 68. Interchanging the two splits proves the same for the second. [Catalogue degree check](HighDegree40.lean)

### Both failures require the same catalogue type

If both splits fail, **each contains a copy of entry 68, and the other center has degree fourteen in that copy**. Either split having a full star through its center would rule out simultaneous failure. Each selected copy has five triples avoiding both centers, and at least two of those triples occur in both copies.

To check this, permute the six interior vertices other than the root. The 1,296 patterns with two narrow splits are covered by [twenty representatives](FrameOrbits40.lean). In any copy of entry 68 the other center already has degree at least ten, by the preceding common-occurrence count. Its possible positions have degree eleven or fourteen. This gives three alternatives for each split: entry 88, entry 68 with an opposite center of degree eleven, and entry 68 with an opposite center of degree fourteen.

For each individual color, use its representative perfect matching and place the two named centers on every ordered pair of distinct exterior vertices. Record their partners in the interior, whether their joining edge has this color, and the marked triples belonging to the first split, the second split and their union. In each collection count separately the triples meeting neither center, just the first, just the second, or both. A full coloring uses each interior-to-center edge once and uses the edge between the two centers once. Its marked occurrences must cover the triples in the two proposed blockers. Its union of marks must at least meet the larger of the two demands in each cell.

The [Lean checker](JointBlockers40.lean) assigns integer weights to these counts. The weights on lower-bound demands are nonpositive. The sum of the fifteen individual color minima over all 72 center placements is a lower bound for the actual total weight. If that lower bound exceeds the weight allowed by the edge capacities and the proposed blockers, their combination is impossible. This eliminates eight of the nine combinations on every representative. In the ninth it also excludes a union containing nine triples avoiding both centers. The catalogue, incidence counts and integer comparisons replay with the pinned Lean version.

## Two narrow splits on the same rooted seven-set guarantee ten wild edges

Suppose two different divisions of the six ordinary points have one of the five score-40 signatures with a single crossing doubled root color. **At least one of those two splits finishes.** Thus in a counterexample each seven-point set containing the prescribed root could have at most one such split. This applies both before and after deleting the root. The remaining seven-point sets with a single such split, and the unrestricted orders 15 and 16, remain open.

By the preceding argument, simultaneous failure requires two copies of catalogue entry 68, with each center occupying a degree-fourteen position in the other copy. Fix the centers at exterior positions 0 and 1. The symmetries of entry 68 act transitively on its four degree-fourteen positions, so we can use catalogue labels 8 and 4 for the center and opposite center of each copy. Fix the first copy. For the second, permuting the remaining seven labels gives all 5,040 relative placements. The checker verifies the permutations used to identify equivalent placements. [Normalization and grouped tests](PairedPriceCheck.lean)

For each of the twenty seven-point representatives, first group the exterior vertices by membership in two or three named positions. An edge joining an interior vertex to a named position, or joining two named positions, is used once in a coloring. In each group of triples, the numbers of marks in the two splits and in their union must cover their respective prescribed triples. An integer weight for a required mark is nonpositive. The required counts therefore give an upper bound on the total weight. Minimizing the same weight independently over all placements for each color and adding those minima gives a lower bound. A strict excess rules out the proposed copies.

Nine representatives are exhausted by the grouped tests. The other eleven leave four inequivalent placements each. For these 44, use a weight on each of the 63 interior-to-exterior edges, the 36 exterior edges, and the 38 required triples of each split. Each split has only two marks to spare. The checker enumerates all distinct perfect matchings extending each individual color, verifies its minimum number of marks outside the two copies, and drops a matching only if it already exceeds one of the resulting budgets. The same upper and lower weight comparison rules out every remaining placement. The price search uses floating-point optimization to propose weights. Lean checks all bounds using integer arithmetic. [Exact matching check](PairedExact40.lean) · [Weights](paired-certificates.txt) · [Search run](https://github.com/NOELOO6/wild-number/actions/runs/47029092170)

Run `bash verification/replay.sh coupled-splits` with Lean 4.19.0 to replay the finite certificates. The final theorem covers all twenty representatives. The passage from an arbitrary coloring to its matching rows and the two required copies is the counting argument above. [Lean coverage theorem](PairedCoverage40.lean) · [Hosted replay](https://github.com/NOELOO6/wild-number/actions/runs/47029646274)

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
