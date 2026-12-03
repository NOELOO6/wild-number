# Extending a six-set with one repeated color

**Ten wild edges suffice on K16 whenever the fifteen edges among some six vertices use fourteen colors.** The full [hosted replay at commit 72d3c85](https://github.com/NOELOO6/wild-number/actions/runs/47019470885) passed all four searches. None of the ten-vertex seeds could even be extended to the prescribed eleventh vertex while avoiding a known winning layout. Together with [the rainbow-six theorem](README.md) and [the rooted rainbow-five count](five.md), this leaves only the four patterns on six vertices with two repeated colors for unrestricted K16.

| Base positions for the four stars | Labeled ten-point seeds | Up to base symmetry | Extensions to eleven |
| --- | ---: | ---: | ---: |
| 4, 5, 0, 1 | 2,444 | 307 | 0 |
| 4, 5, 0, 2 | 3,830 | 973 | 0 |
| 4, 0, 1, 2 | 5,306 | 2,653 | 0 |
| 0, 1, 2, 3 | 13,246 | 860 | 0 |

Give edges 01 and 23 color 0. Use the other edge indices in lexicographic order as their colors, leaving color 9 unused. Each of the six base vertices must have a different outside partner in color 9. Of these six partners, at most two also have an edge of color 0 to a base vertex. Indeed, only base vertices 4 and 5 still need such an edge. Choose four of the six color-9 partners that have no color-0 base edge. Up to symmetries of edges 01 and 23, the four corresponding base vertices have one of four shapes. The four lists in the program represent the complements of a paired pair, a pair on distinct doubled edges, a mixed pair, and the pair 45.

1. Enumerate the six-tuples of star colors at one chosen partner. They are distinct, respect the base edges, use color 9 and avoid color 0. Exclude a seven-point win or a rainbow six-set. There are 2,592 stars in 166 classes under the 16 base symmetries.
2. For every pair of stars, test every proper color on the edge joining their centers. Store every choice for which all six- and seven-sets among the eight vertices still avoid the success tests. Do this for representatives and transport the color masks by permutations. Their symmetry on exchanging the two stars is checked.
3. Pick one star at each prescribed base position, retaining all allowed colors on the edges between their centers. Check the six- and seven-sets involving each new vertex as soon as all of their edges are colored. This leaves 2,444, 3,830, 5,306 and 13,246 labeled ten-point seeds in the four searches. Identify seeds related by symmetries of the base preserving the chosen four positions.
4. Adjoin the color-9 partners of the remaining two base vertices. Then choose the partner of the least missing color at vertex 0 until there are sixteen vertices. At every stage, the named partner must exist in any full coloring. Enumerate all possible colors of its other edges to the existing vertices. For each newly colored six- or seven-set, discard the extension if it is rainbow on six or gives a winning start on seven, using precisely the sufficient conditions in [the rainbow-six proof](README.md). If a branch reaches sixteen vertices, the program reports a nonzero survivor count and exits unsuccessfully.

Compile [the self-contained C++ program](one_repeat.cpp) with a C++17 compiler and optimization. Run the binary with each argument from 0 through 3. The four searches are also available as the manual GitHub Actions workflow **Check the one-repeat K16 search**. A completed search is a computational result depending on the C++ program and its compiler. The preceding rainbow-six and rainbow-five certificates have their own Lean replays.
