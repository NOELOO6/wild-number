# Transfers between exterior blocks can be necessary at K15

In each of [ariavitt's five isolated-triple profiles](https://github.com/ariavitt/wild-number-complete-graphs/blob/1c3b6ce91bc5bae3303e087ca09daac50c007a42/rooted-search15.md) there is a coloring for which a repair **must move a vertex from one exterior block to another**. This holds even if all three vertices of the isolated block can leave. In these same examples every three-cycle fails, yet two disjoint swaps suffice.

## Why this tests the entire restricted family

Label the five initial triples and call the isolated one $T=\{0,1,2\}$. Give the final triples labels in any order. Suppose each exterior vertex finishes either in its original block or in the block labeled $T$. For each exterior block, its departing vertices must be replaced by the same number from $T$. Pair them arbitrarily within that block. Thus disjoint swaps between vertices of $T$ and their assigned partners realize the same final sets. This argument works for any labeling and does not restrict the sequence of intermediate moves.

For each vertex of $T$ choose itself or one of the twelve exterior points, without reusing a target. There are

$$1+3\cdot12+3\cdot12\cdot11+12\cdot11\cdot10=1753$$

assignments, including repetitions of the same unlabeled partition. None works on any of the five new inputs. The following swaps connect every color while moving just four vertices.

| Profile | Swap involving T | Exterior swap |
| --- | --- | --- |
| 8 | 0 ↔ 3 | 5 ↔ 12 |
| 9 | 0 ↔ 5 | 3 ↔ 10 |
| 10 | 0 ↔ 3 | 5 ↔ 10 |
| 11 | 0 ↔ 5 | 3 ↔ 4 |
| 12 | 0 ↔ 5 | 3 ↔ 12 |

These are further modifications of the [first five obstructions](four-vertices.md), obtained by interchanging colors along alternating cycles and exchanging vertex labels in compatible subsets of color classes. The data preserve the canonical starting layout and matching in every profile. The result rules out a class of universal repair arguments. The ten-edge conjecture for arbitrary colorings remains open.

## Reproduce

The [colorings and repairs](no-star.json) are included. The [Lean enumeration](Star.lean) also checks the entire coloring and the [four-vertex conditions](FourVertices.lean). It uses Lean 4.19.0's trusted native evaluator. Python 3 independently tests the assignments using closed-set masks. Run from this directory.

```sh
set -eu
d=$(mktemp -d)
export LEAN_PATH="$d"
python3 check_four.py --star > "$d/StarExamples.lean"
lean -o "$d/Rotations.olean" Rotations.lean
lean -o "$d/FourVertices.olean" FourVertices.lean
lean -o "$d/Star.olean" Star.lean
lean "$d/StarExamples.lean"
```
