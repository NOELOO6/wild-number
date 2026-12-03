# Four vertices can be necessary in every rooted K15 profile

There is a proper minimum coloring and a layout in each of the five isolated-triple profiles such that **no permutation of three or fewer vertices repairs the layout**. In all five examples two disjoint swaps on three blocks succeed, so the minimum number of vertices moved is exactly four. Every example has a ten-edge witness. The obstruction concerns how to find it from the specified start.

The initial layout has just one failed cut, the triple {0,1,2} in color zero. Its other four blocks form a connected cubic multigraph when contracted along the six remaining edges of that color. We use [ariavitt's profile numbering, starting layouts and seed colorings](https://github.com/ariavitt/wild-number-complete-graphs/blob/1c3b6ce91bc5bae3303e087ca09daac50c007a42/rooted-search15.md). We generated new colorings by interchanging two colors on alternating cycles of the completed sixteen-point matching system. The moves preserved color zero. The original seeds [allow rotations](README.md).

| Profile | First swap | Second swap |
| --- | --- | --- |
| 8 | 0 ↔ 3 | 1 ↔ 9 |
| 9 | 0 ↔ 5 | 2 ↔ 6 |
| 10 | 0 ↔ 3 | 5 ↔ 11 |
| 11 | 0 ↔ 3 | 1 ↔ 14 |
| 12 | 0 ↔ 3 | 1 ↔ 11 |

## Verification

The [data](four-vertices.json) contain the fifteen matchings, initial partition and repair for each profile. The [Lean checks](FourVertices.lean) verify the entire edge coloring, the unique failed cut, failure of all 105 transpositions and both orientations of all 455 three-cycles, and success of the two listed disjoint swaps. This exhausts permutations supported on at most three vertices because the identity also fails. The kernel statements are finite Boolean tests using the trusted native evaluator. The interpretation in terms of graph connectivity follows by contracting the two wild edges of each triple and checking every cut of the five blocks up to complementation.

Run from this directory with Lean 4.19.0 and Python 3. The Python check uses closed sets and regenerates the representatives independently of the Lean crossing-edge test. No network access is required.

```sh
set -eu
d=$(mktemp -d)
export LEAN_PATH="$d"
python3 check_four.py > "$d/FourExamples.lean"
lean -o "$d/Rotations.olean" Rotations.lean
lean -o "$d/FourVertices.olean" FourVertices.lean
lean "$d/FourExamples.lean"
```
