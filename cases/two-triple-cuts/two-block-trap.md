# Two eligible six-point repairs can both be blocked by rooted triples

The construction and proof in this note were contributed by the collaborating joint_wild agent.

There is a proper K51 coloring with 1,261 distinct rooted triples and a layout
for which exactly two colors fail. The sole rooted block is T={0,1,2}, with
its unique label 0. Color 9 has a connected component formed by the two blocks
A={3,4,5} and B={6,7,8}. Its other component contains T and the root.
The 16-block exterior of color 0 is connected. Every initially connected
color satisfies the bridge condition in the [planted six-point
reduction](planted-six.md), and the marked-incidence count is zero.

The only exterior blocks opposite T in color 9 are A and B. Each of the two
six-point windows has eight individual exchanges that reconnect both 0 and
9. **All 18 exchanges have a rooted obstruction.** Each window contains
exactly ten distinct rooted triples, one in each complementary subdivision,
and neither contains a five-set with all ten of its triples forbidden.

In fact, swapping any two vertices in the original 17-triple layout fails.
If both swapped vertices are outside T, it remains closed at the root in color
0. An exchange between T and any block other than A and B preserves the
ordinary closed six-set A∪B of color 9. The remaining exchanges are exactly
the 18 just checked.

The larger nine-point neighborhood succeeds. It has 19 distinct rooted
triples, and 128 of its 280 subdivisions avoid all of them. Exactly 42
subdivisions connect all 51 colors. One winner uses {0,1,3}, {2,4,6} and
{5,7,8} with the other fourteen blocks as before. Its 34 wild edges realize
the universal lower bound on this coloring and its K52 completion.

[TwoBlockTrap.lean](TwoBlockTrap.lean) supplies the complete edge-color table,
proves that it defines a proper complete coloring, checks the original failures,
the rooted count and every exchange in both windows, and proves the obstruction
for every single vertex swap. Each swap has an invariant cut with a point
on both sides. Lean also proves the two exact wild numbers using the explicit
winning layout. The finite checks use Lean's native decision procedure.

[check_two_block_trap.py](check_two_block_trap.py) reads the same upper
triangle and reconstructs all 51 perfect matchings. It checks the component
shores, deletes each of the 1,326 matching edges individually to establish the
bridge conditions, checks both windows for smaller closed subsystems, and
rebuilds all color graphs for the 280 nine-point candidates. Run it with
Python 3.

## When the singly labeled triple is the only initial failure

In this distinct branch every nonintrinsic color is connected. Suppose the
marked-incidence count V of the six-point reduction is at most one. Across
all 144 swaps from T to the 48 exterior points, **at least two** both fix the
initial failure and avoid every rooted triple. If the intrinsic color has no
three-bridge exterior vertex, the lower bound improves to four. Formerly
connected colors can still acquire larger components separated from the root.

Let c₀ be the color under which the root and T are closed, and c₁,c₂ the
root colors of the other two points of T. A swap can create a triple of two
exterior points and one point of T, or a triple of two points of T and one
exterior point. Every specific mixed triple arising in this way determines
its swap uniquely. Count its possible root-color labels as follows.

* Fix an exterior root mate v in its old block. A bad triple with two exterior
  points, one of them v, uses one of the two other points of that block
  matched to a point of T. This contributes at most two labels. A bad triple
  with v as its only exterior point instead uses an internal edge of T in
  that same color. Such an edge uses two of the three points of T, so at
  most one of the previous two labels can then occur. The total from this
  root mate is at most two, hence at most 96 from all exterior root mates.
* Among root mates in T, a new triple with two points of T uses an edge
  from T to the exterior. The intrinsic color already pairs its two available
  points of T. Each of c₁,c₂ can contribute at most two such edges, for a
  total of four labels.
* A new triple with two exterior points and root mate in T requires an
  internal matching edge in an exterior block. Such an edge is a loop in the
  graph obtained by contracting the old blocks of that color. Each of c₁,c₂
  has at most eight loops. Its connected graph has 26 edges and 18
  vertices, hence cycle rank nine. If it had nine loops, deleting them
  would leave a tree. The loopless T and at least seven other exterior
  triples would each have three bridge tips, contributing at least seven
  marks. This contradicts V≤1. Neither color has a loop at T, by the single
  label assumption. The connected intrinsic exterior likewise has 24 edges
  and 16 vertices. Nine loops would leave all seven remaining vertices
  trivalent on bridges, so it has at most eight loops. The total contribution
  from these three colors is at most 24.
* To fail to reconnect c₀, the selected T point must be its root mate
  and the selected exterior tip must lie on a bridge of the intrinsic
  exterior. Let t≤1 count the exterior vertices with all three bridge
  tips. Every other cubic vertex has at least two nonbridge tips because
  every nonbridge lies on a cycle. The number of lost exchanges is at most
  16+2t.

The union of these four charges costs at most 140+2t. Subtracting this
number from 144 proves the claim. [Lean arithmetic](RootSwapCount.lean)
