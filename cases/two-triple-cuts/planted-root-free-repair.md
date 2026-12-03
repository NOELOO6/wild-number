# Simultaneously repairing the old colors and removing every rooted triple

For **every singly labeled rooted triple T in every K51 coloring**, there
is a layout containing T and one exchange between T and another triple
which connects every originally failed color and leaves **no rooted
one-triple obstruction in any color**. More than 24 per million of layouts
containing T have such an exchange. A previously connected color can still
acquire a component on two or more triples. The proof leaves those failures
open.

Use the source of [the planted six-point theorem](planted-six.md) with Y+V<2,
which has conditional probability above 1,999 per million. T is its sole
rooted block and its unique intrinsic color has connected exterior. With
Y=0 the [whole-layout swap count](two-block-trap.md) already supplies at
least two exchanges meeting both conclusions. With Y=1 there is exactly
one further failed color d, with two connected components, and V=0. Work in
its component opposite T.

The two points of T other than the intrinsic root mate will be called its
free tips. Exchanging either free tip with a nonbridge tip in the opposite
component reconnects both original failures. Every other original block
remains free of rooted obstructions. It is enough to show that some such
exchange produces two triples free of rooted obstructions.

## The two link graphs

For a free tip i let Xᵢ contain the exterior points x for which T−i+x is
rooted. Each ordinary pair is in at most three distinct rooted triples:
each endpoint can supply at most one root color, and the color of that pair
has a unique root mate. Since T itself contributes, |Xᵢ|≤2. Write X for
the union for the two free tips, with s points in exactly one set and t in
both, and write k=s+t. Thus s+2t≤4.

In the graph Gᵢ on the 48 exterior vertices, xy is an edge when {i,x,y}
is rooted. At fixed x, the colors rooted at i and x each give at most one
neighbor. A color rooted at y must color the edge ix, again giving at most
one neighbor. Thus Gᵢ and their common graph G have maximum degree three.

**G has no K4.** On a four-clique all these degree bounds are tight. For
each tip its root color induces a perfect matching on the four vertices.
Each remaining edge has a unique orientation naming the exterior root mate.
Every vertex has one outgoing and one incoming arc, so the four remaining
edges form a directed four-cycle. The two tips' own matchings are disjoint
by proper coloring. Their directed cycles also cannot share an arc, since
a matching rooted at the arc source cannot match both tips to the same
target. No two oriented four-cycles satisfy both conditions: normalize
the first to (0123) and inspect the six choices of the other. This is also
[checked in Lean](PlantedRootFree.lean). A subcubic K4-free graph on n
vertices has at most floor(n/2) triangles. Triangles sharing a vertex must
share an edge; the two form a diamond, in which no vertex can belong to a
third triangle. The triangle clusters use three vertices per single
triangle or four per pair.

For B={x,y,z}, swapping free tip i with z produces a rooted block exactly
when z belongs to Xᵢ or xy belongs to Gᵢ.

## Blocks with three nonbridge tips

If all six free-tip swaps at B produce a rooted block, count the possible
B by their special points B∩X. With no special point B is a triangle in
G, giving at most floor((48−k)/2) choices. With one special point x,
its two partners must both be neighbors of x outside X in G. If e counts
the edges of G on X, summing binom(3−degₓ,2)≤3−degₓ gives at most 3k−2e
choices. With two special points x,y, the edge xy must belong to G. If
one belongs to only one Xᵢ, the third point must belong to the other free
tip's neighborhood at the opposite endpoint, with at most two choices
besides the edge xy. This gives at most 2e more choices. There are at
most binom(k,3) triples entirely in X. The total is consequently at most

    p = floor((48−k)/2) + 3k + binom(k,3).

There is one exception to this total. When t=2, allow up to 46 additional
blocks containing both doubly special points. No two additional blocks
are disjoint. Thus the number of unordered disjoint pairs of candidates
is bounded by binom(p,2)+46p·1[t=2]. If a matching must map the two
triples onto each other, replace 46p by 3p: the matching color is determined
by which of the three points of the nonexceptional triple maps to one
specified special point, and its image determines the partner triple.

## A block with two specified nonbridge tips

Write B=(z;a,b), designating a,b as nonbridge tips. If all four available
free-tip swaps at a,b produce rooted triples, then whenever a is nonspecial
the edge zb belongs to G, and likewise with a,b reversed. For a fixed
bridge socket z and no special endpoints this gives at most binom(3,2)=3
pairs. If exactly one endpoint x is special, z must be in its three-point
G-neighborhood. Given z there are at most two choices of the nonspecial
endpoint if x is singly special (one Gᵢ constraint, with x already a
neighbor of z), and at most 46 if x is doubly special. If both endpoints
are special, any singly special one forces the center into a three-point
neighborhood of the other endpoint. Two doubly special endpoints allow
at most 46 centers. Thus the number of oriented candidates is at most

    o = 144 + 6s + 138t + 3 binom(k,2) + 43 binom(t,2).

A second count retains the exact subset J of X used by the three points,
including z. The following quantities g(J) bound the number of oriented
candidates using precisely J.

| J | No dual | One dual | Two duals |
|---|---:|---:|---:|
| Empty | 3(48−k) | | |
| A specified singleton | 9 | 141 | |
| A specified pair | 7 | 51 | 138 |
| A specified triple | 3 | 3 | 3 |

For a singleton, the special point can be the center (three choices) or
a special endpoint counted above. For a pair, add the possibilities with
both special endpoints and with each of the two as the center. A given
triple has only three choices of center. Let Dᵣ be the resulting upper
bound on the number of unordered choices of r disjoint candidate blocks:
choose pairwise disjoint nonempty masks J, multiply their g(J), and
choose all other blocks from g(∅) by a binomial coefficient. Repeated
orientations of the same triple can only enlarge these upper counts.

## Pricing the component opposite T

For prescribed disjoint triples E₁,…,Eᵣ in the exterior, their conditional
probability of appearing in a layout containing T is 1/Lᵣ, with
Lᵣ=∏ᵢ₌₀ʳ⁻¹ binom(47−3i,2). Count cases in which every feasible repair
acquires a rooted block. Each opposite vertex with at least two nonbridge
tips must be an oriented candidate.

The opposite component has j triples and r root singletons, with r=j mod
2, and cycle rank (j−r)/2+1. Each component with a cycle after deletion of
the bridges has ordinary cubic vertices only. If it has v vertices and a
bridge port, its number of edges is at most (3v−1)/2, so its cycle rank is
at most v, with equality only for a single loop vertex. If it has no bridge
port, it is the entire opposite component, and every ordinary vertex has
nonbridge tips. For j≥6 at least four vertices therefore have nonbridge
tips; charge D₄/L₄. The same charge covers every small component with
four such vertices. A vertex touched by a nonbridge has at least two
nonbridge tips.

The remaining cases are as follows.

- **j=2.** A pure pair has three parallel edges, so both blocks enter the
  three-nonbridge count and must be images in one matching. An opaque pair
  has a loop on each block. The first candidate with a loop on a,b
  determines d by its edge ab, and fixes the other bridge socket d(z).
  At most one d-edge can have both its endpoints inside that socket's
  three-point G-neighborhood, and at most k additional d-edges touch X.
  Divide by two to count the unordered pair. The charge numerator on L₂
  is binom(p,2)+3p·1[t=2]+floor(o(1+k)/2).
- **j=3, two loops.** Both loop blocks determine d and the remaining
  center, whose points are their two bridge mates and the root mate.
  Charge at most min(binom(o,2),D₂)/L₃.
- **j=3, one loop.** The other two blocks share two parallel edges. The
  root mate is the bridge socket on one of them, and the bridge mate of
  the loop socket is the bridge socket on the other. Once the loop fixes
  d, choose the two nonbridge tips at the root mate. Their d-mates
  determine the last block. With a,b singly and doubly special points still
  available outside the selected loop, there are at most
  3+2a+46b+binom(a+b,2) such unordered pairs by the fixed-center bounds.
  Sum this expression over the loop's mask, weighting by g(J), and divide
  by L₃.
- **j=3, no loops.** If all three vertices carry a cycle, the root mate's
  block has two internal tips and the others three each. Thus the other two
  are joined by exactly two edges and both are three-nonbridge candidates.
  There are at most four matching colors contributing two of the nine
  cross edges. The two unused tips' mates and the root mate determine the
  third block. Charge 4(binom(p,2)+46p·1[t=2])/L₃.
- **j=4 or 5.** With only three nonbridge-bearing vertices, their total
  cycle rank is three, forcing three individual loop vertices. Charge
  H=min(binom(o,3),D₃) choices of loop blocks. At j=4 the three bridge
  mates form the center. At j=5 those three and the root mate are
  distributed in pairs to two adjacent centers. Their remaining sockets
  constitute one of 26 possible matching edges, whose endpoints can be
  assigned in two orders to any of the three pairings. Charge H/L₄ or
  156H/L₅ respectively.

These exhaust the connected cubic multigraphs of the smaller orders. For
j=3 this also follows from the bridge tree and its rank two: one loop
requires a two-cycle on the remaining active vertices; with two active
vertices both are loops. The independent checker enumerates the complete
adjacency matrices including loops and parallel edges.

## Final count

The largest upper charge occurs at s=0,t=2. Its five terms, grouped by the
two-block case, four candidate blocks, and the remaining j=3,4,5 cases,
total exactly 692649984749/350754275456200, below 1,975 per million.
Subtracting from 1,999 per million leaves more than 24 per million.

Replay both commands from this directory.

```sh
python3 planted_root_free_repair.py
python3 check_root_free_repair.py
```

The [exact charge calculation](planted_root_free_repair.py) visits all nine
special-set types. The [independent checker](check_root_free_repair.py)
classifies the small multigraphs by removing each edge, and recomputes all
disjoint-mask coefficients by polynomial multiplication. [Lean](PlantedRootFree.lean)
checks the four-cycle obstruction, cycle-rank comparisons, maximum integer
price and final margin. The proof combines those checks with the incidence
and bridge arguments above.
