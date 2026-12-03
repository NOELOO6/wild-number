# Rotating three vertices in the five rooted K15 examples

[A transfer between exterior blocks can also be necessary in each profile](exterior-transfer.md)

[New obstructions requiring four moved vertices in every profile](four-vertices.md)

[ariavitt's five-profile analysis](https://github.com/ariavitt/wild-number-complete-graphs/blob/1c3b6ce91bc5bae3303e087ca09daac50c007a42/rooted-search15.md) builds on the [two-triple cut bounds](../pair-cuts/). The examples and their two-exchange repairs are ariavitt's. The counts below concern the smaller search in which two exchanges share a vertex and the three vertices belong to distinct triples.

In each supplied layout the isolated triple is {0,1,2}. Even after choosing **which vertex leaves that triple**, a rotation can connect all fifteen colors. Each column tests 108 choices, from twelve ordered pairs of exterior blocks and nine choices of one vertex from each. All single exchanges fail.

| Profile | Vertex 0 | Vertex 1 | Vertex 2 | Total |
| --- | ---: | ---: | ---: | ---: |
| 8 | 10 | 16 | 10 | 36 |
| 9 | 7 | 9 | 14 | 30 |
| 10 | 11 | 4 | 13 | 28 |
| 11 | 7 | 14 | 11 | 32 |
| 12 | 14 | 8 | 8 | 30 |

These are five individual colorings. A profile specifies only one matching, leaving fourteen others free. A general argument would have to control their simultaneous obstructions.

## Reproduce

From this directory with Lean 4.19.0 and Python 3, run the following. The generator checks the input digests after JSON normalization and validates the matchings. Python enumerates closed sets. Lean independently checks crossing edges for each union of one or two triples using `native_decide`, which trusts the native evaluator. These cuts suffice because every proper nonempty union of three or four of the five blocks has a complement of one or two. Joining each triple by a tree costs ten edges.

```sh
set -eu
d=$(mktemp -d)
src=https://raw.githubusercontent.com/ariavitt/wild-number-complete-graphs/1c3b6ce91bc5bae3303e087ca09daac50c007a42
for file in one-swap-obstructions.json one-swap-rooted-additions.json
do
  curl -fsSL "$src/$file" -o "$d/$file"
done
python3 generate.py "$d" > "$d/RotateExamples.lean"
lean -o "$d/Rotations.olean" Rotations.lean
LEAN_PATH="$d" lean "$d/RotateExamples.lean"
```
