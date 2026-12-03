# Rooted-triple incidences in closed six-sets

Fix any vertex r of any minimum proper K52 coloring. Call a six-set ordinary if it avoids r, and closed if some color matches its six vertices internally. If a rooted triple has f matching-color labels, it occurs in exactly **114−22f ordinary closed six-sets counted with their closing colors**. The total number of incidences is therefore $H=114m-22\cdot1275$, where m counts the distinct rooted triples. Lean derives both identities from the proper coloring. [Individual and total incidence theorems](RootTripleCofaces.lean)

For a fixed triple T, three colors join r to T. These colors cannot close any ordinary set containing T. Three colors occur on the internal edges of T. The intersection of these two color sets consists of precisely the f labels of T. Each of the 45+f colors outside their union covers T with three ordinary matching edges and determines one six-set. Each of the 3−f internal colors outside the root colors covers T with two ordinary matching edges. Any of its other 23 ordinary matching edges completes the six-set. This gives $45+f+23(3-f)=114-22f$. Summing over the distinct rooted triples counts all 1,275 labels once. The Lean proof establishes a bijection with three-element subsets of the 25 ordinary matching edges before doing the incidence count.

## Inequalities for any subfamily

For a closed six-set let t count the closing colors, a count its distinct intrinsic triples and u count the unordered divisions of the set having at least one intrinsic half. Use the sums $D=\sum(t-1)$, $C=\sum\binom t2$, $F=\sum u$ and $H=\sum ta$ on any chosen family. The inequalities $a+3t\le15$, $a\le2u$ and $1\le t\le5$ give all of the following.

| Inequalities involving alternating six-cycles | Inequalities independent of C |
| --- | --- |
| $H+6D\le4F+6C$ | $H\le8F$ |
| $H+4C\le2F+12D$ | $7H\le38F+6D$ |
| $H+6C\le2F+15D$ | $5H\le14F+24D$ |
| $4H+3D\le23F+3C$ | $H\le2F+8D$ |
| $5H+12C\le22F+30D$ | |

For each inequality it suffices to substitute the five values of t on one set and sum the result. All nine inequalities hold for the graph-level counts of any ordinary closed subfamily. For the entire family, Lean substitutes the exact H computed from the deleted vertex. [Regional inequalities](SixSetFacets.lean) · [Unrestricted graph theorem](ClosedSixBudget.lean)

For a region on q ordinary vertices, at most $\binom q3/2$ alternating six-cycles lie entirely inside. The two edges of a length-two path determine its color pair and hence its alternating component. There are $3\binom q3$ such paths and each six-cycle uses six. This bounds duplicate labels inside the region. Applied to the exterior family, the last column then places a lower bound on the lost subdivisions outside. The same calculation with interior and exterior exchanged also bounds the losses inside. A hosted test compared these estimates with explicit proper colorings on 66,152 regions. [Regional enumeration](https://github.com/NOELOO6/wild-number/actions/runs/47195429195)
