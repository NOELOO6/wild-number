# Fourteen rooted searches for K15

Every minimum proper coloring of K15 extends to a fifteen-color one-factorization of K16. The added vertex must remain free of wild edges. Lean reduces the original problem to fourteen extension searches that keep this vertex at a specified position in a fully colored six-set. Solving all fourteen would prove that ten wild edges suffice for K15. [Graph theorem and task definition](RootedSearch15.lean)

| Edges in the two repeated colors, or other base type | Possible positions of the added vertex, up to symmetry | Count |
| --- | --- | ---: |
| All fifteen colors distinct | Any vertex | 1 |
| One color repeated on two disjoint edges | On a repeated edge, or outside both | 2 |
| Alternating four-cycle | On the cycle, or outside it | 2 |
| Five-vertex path | Center, next to the center, endpoint, or isolated | 4 |
| Four-vertex path and separate edge | Internal path vertex, path endpoint, or separate edge | 3 |
| Two disjoint three-vertex paths | Center or endpoint | 2 |

Start with a rainbow five-set through the added vertex. Some extension uses at least thirteen colors, each at most twice. With thirteen colors, its two repeated matchings form one of the four shapes in the table. For each shape Lean enumerates the permutations preserving the two matchings as an unordered pair. Their vertex orbits give the eleven positions in the bottom four rows. With fourteen colors, the two edges of the unique repeated color give two orbits. With fifteen colors, all six positions are equivalent. Every permutation used on the six vertices extends to all sixteen vertices. The proof also extends the induced permutation of the used colors to the entire palette. [Rooted five-set and extension](../../k16/rainbow-six/HighColorSix.lean) · [Vertex orbit certificate](RootRoles.lean) · [All colored initializers](RootInitializers.lean)

Each search receives the specified colors on the first six vertices. It must produce at most ten wild edges connecting all fifteen colors and avoiding the specified base vertex. The graph theorem transports their connecting paths and projects the witness back to the ordinary fifteen vertices. The finite orbit certificates use Lean’s native evaluator. Run `bash verification/graph-bounds.sh rainbow-k16` from the repository root.

## Deletions of vertex-transitive completions

If the completed K16 coloring has a transitive group of vertex symmetries allowing global color permutations, every deletion has wild number ten. Indeed, the K16 theorem provides a successful ten-edge drawing. The degree count forces exactly one untouched vertex. A symmetry takes it to the prescribed vertex, and removing that vertex preserves connectivity in every color. This hypothesis concerns the symmetries of the completion. [K16 exhaustive proof](../../k16/rainbow-six/exact.md) · [Lean transfer theorem](../../one-extra/OrbitDeletion.lean)

More generally, for an even order $N\ge4$ not divisible by three, let $b=\lfloor 2N/3\rfloor$. A working drawing at that budget has a unique untouched vertex because $3b<2N$. The proof of the universal lower bound gives $2N\le3|W|+2u$, where $u\le1$ counts untouched vertices. Any vertex in the orbit of the untouched vertex can be deleted at the same cost. For a vertex-transitive completion the sharp bound on a prescribed deletion is therefore equivalent to the sharp bound on the completion. Lean checks this implication with its ordinary kernel. The K16 input in the first application uses exhaustive C++ computation. [Degree inequality and unique untouched vertex](../../../verification/exact/UniversalLower.lean) · [Deletion equivalence](../../one-extra/OrbitDeletion.lean)

## Prescribing candidate singletons in a rainbow six

In every K16 coloring with a rainbow six-set, **at least three vertices of that six-set can be deleted with ten wild edges sufficient on the remaining K15**. Choose any four candidate singletons in the six-set. The following exhaustive argument guarantees a winning layout whose singleton is one of those four. If at most two of the six vertices were winning singletons, four others could be chosen, contradicting the guarantee.

Label the six vertices 0 through 5 and name the colors by the fifteen edges between them. By symmetry the chosen four can be 0 through 3. Each of the ten exterior vertices has a star of six spokes to the base. These spokes must have distinct colors and each avoids the colors already used at its base endpoint. For the seven-set comprising the base and the star, test every chosen candidate singleton. At each singleton, try the ten unordered splits of the other six points. A split can win by the score or profile rules, and two narrow splits at the same singleton also guarantee a win. Seven-sets with a tripled color supply no exclusion. [Seven-point criteria](../endgame/) · [Profile table certificate](../../k16/rainbow-six/WinningProfiles.lean) · [Two-split criterion](../endgame/parity40.md#two-narrow-splits-on-the-same-rooted-seven-set-guarantee-ten-wild-edges)

There are 9,612 stars on which these tests find no winning singleton, in 213 orbits under the permutations preserving the chosen four. Two such stars must differ at each base vertex. Some color unused by both must be possible on the edge between their centers. For each possible joining color, check all six seven-sets obtained by removing one base vertex. On each set only the chosen singletons still present may supply a win. This gives a necessary pair-compatibility graph.

Ten exterior stars must cover each of the sixty missing base vertex–color pairs exactly once, and must form a clique in the compatibility graph. The checker fixes one representative star, selects an uncovered cell of smallest available degree and branches over every compatible star covering that cell. An empty cell excludes the current branch. Across all 213 starts the search visited 772,784 nodes and found zero covers. With five allowed singletons the separate replay found 4,980 stars, 44 orbits and zero covers after 9,674 nodes. [Four-candidate hosted replay](https://github.com/NOELOO6/wild-number/actions/runs/47040891905) Run the following commands from the repository root. [Exhaustive checker](rainbow-roots.cpp)

```sh
g++ -std=c++17 -O3 cases/k15/rooted-search/rainbow-roots.cpp -o /tmp/wild-rainbow-roots
/tmp/wild-rainbow-roots 4 cover
```

A prescribed vertex lying in the same color-permuting symmetry orbit as at least four points of the rainbow six therefore has a winning deletion. The unrestricted K15 conjecture still requires the actual added vertex to be a winning singleton. The exhaustive star calculation here runs in C++.

With one and two prescribed candidates the pair test admits star covers. The connecting colors for different pairs must still agree at their common endpoints. These covers establish the limit of the pair test and do not give counterexamples. [One-candidate cover](https://github.com/NOELOO6/wild-number/actions/runs/47041055697) · [Two-candidate cover](https://github.com/NOELOO6/wild-number/actions/runs/47041072645)

## Completing the exterior colors

Each color occurs on one edge of the rainbow six and four spokes. Its remaining six exterior vertices must be paired into three edges. In particular, their pairing must be one of the fifteen perfect matchings on six points. All fifteen colors together must cover the 45 exterior edges exactly once. [Lean exterior counts and unique edge colors](RainbowExterior.lean)

This rules out both displayed pairwise-compatible covers. Number their ten stars from 0 in the order printed in their runs. In the one-candidate cover, star 8 still needs color 13. Each possible exterior partner either already uses color 13 or makes a winning seven-set when the joining edge gets that color. In the two-candidate cover, the same obstruction occurs at star 1 in color 9. Lean checks the two rows directly. [Finite Lean certificates](CoverObstructions.lean)

The `colors` mode of the checker keeps all permitted colors on every pair. For a partial selection it projects each of the fifteen possible perfect matchings onto the exterior vertices already present. It requires one projected matching per color and exactly one color per selected exterior edge. A prospective star also needs distinct colors on its edges to the selected stars. For symmetry, start with a star of smallest orbit index in the completed cover. The final two command arguments select an orbit shard and a stride. For example, `/tmp/wild-rainbow-roots 5 colors 0 1` checks the entire five-candidate case, excluding all 44 starts in 3,071 nodes. A surviving cover in this mode still needs the seven-set tests with three or more exterior vertices.
