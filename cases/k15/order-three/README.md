# Rotations of order three on K15

**Every vertex deletion of a minimum proper K16 coloring with a nonidentity color-permuting symmetry of odd order has wild number ten.** This covers K15 colorings whose symmetry disappears on deletion. For order three, all 24 fixed-vertex cases and all 55 moving-vertex cases passed. The fivefold and sevenfold results also allow any prescribed deletion. [Fixed-vertex verification](https://github.com/NOELOO6/wild-number/actions/runs/47046071712) · [Moving-vertex verification](https://github.com/NOELOO6/wild-number/actions/runs/47047342807) · [Order five](../five.md#deleting-a-point-on-a-moving-ring) · [Order seven](../../k16/two-color-switch/)

To see the group-order conclusion, use Cauchy's theorem to find an element of odd prime order. On sixteen vertices its order can only be 3, 5, 7, 11 or 13. Each such permutation has a fixed point, since none of these primes divides sixteen. Orders 11 and 13 would give a single moving cycle and five or three fixed vertices. In any minimum proper coloring with two fixed vertices, the color of their connecting edge is fixed. Its matching pairs up all fixed vertices, so their number must be even. Thus the unique minimum-color completion of a K15 counterexample would have a vertex symmetry group of order a power of two, including the possibility of order one. The original K15 coloring may have fewer symmetries than its completion. [General fixed-vertex lemmas](../../one-extra/FixedVertexBound.lean)

| Moving triples | Fixed vertices on K16 | Representatives | Compatible labeled choices examined | Choices missed by initial layouts | Direct partition searches |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 1 | 15 | 63,655,627,752 | 133,952,354 | 179,171 |
| 4 | 4 | 9 | 828,756,914,688 | 1,846,726 | 5,810 |

Every compatible choice had a working partition for the prescribed fixed vertex. The counts sum over normalized cases and may include isomorphic colorings. Lean checks the fixed-vertex restrictions, the 91 invariant layouts, the 15 starter classes and the nine fixed-color classes. The final enumeration of compatible choices and their working partitions runs in C++. [Invariant layouts and starter count](OrderThreeCensus.lean) · [Fifteen classes](OrderThreeClasses.lean) · [Nine classes](OrderThreeFrames.lean) · [Pinned exhaustive checker](https://github.com/NOELOO6/wild-number/blob/0c28229ffbf8052400f39b2fc75ecd7491986981/cases/k15/order-three/order-three.cpp)

## Five moving rings

Suppose a color-permuting symmetry of order three moves all fifteen vertices. Its five orbits are rings of three. Add the sixteenth vertex as the prescribed singleton. The five color orbits are named by the rings containing the mates of that singleton.

There are 91 useful layouts preserved by the rotation. One uses the five whole rings. For each choice of three rings there are nine ways to group those nine points by taking one from each ring at three cyclically related offsets. Keep the other two rings as triples. Each layout has five disjoint triples covering every ordinary vertex.

If a color disconnects a layout, it closes a union of two of its six blocks, counting the singleton as one block. Indeed the sides of a closed cut have even size, and all six blocks have odd size. Taking the side with fewer blocks leaves two. The color closes such a union exactly when it is the union of two or three edges of its perfect matching. Two drawn edges within each triple therefore suffice whenever all these cuts are crossed. [Graph cut criterion](../../k16/rainbow-six/BlockCutTest.lean)

## Fifteen matching cases suffice

Choose a starter from each color orbit by taking the matching that pairs the root with position zero on its ring. Rotating a starter gives the other two colors. Its eight edges belong to different edge orbits. To enumerate all starters, fix the root edge, take the least unmatched vertex and branch on every still-unmatched partner whose edge orbit is unused. There are 83,538 choices for each named ring.

The three rotations of each starter block the same subset of the 91 layouts. If the five starters collectively block all 91, one must block at least 19. Name a starter losing the largest number of layouts first. Of the 83,538 possibilities, 9,342 meet the threshold. Relabel the other four rings, shift their independent origins and optionally reverse cyclic order on all five rings. These transformations fix the first starter's root edge and preserve the 91 layouts. They partition the 9,342 possibilities into fifteen classes. The representatives block between 19 and 59 layouts.

## Verification of each case

Fix one representative. The other starters can block at most as many layouts and must avoid its eight edge orbits. Once the four remaining root edges are removed, exactly 28 ordinary edge orbits remain. A pair of starters on the next two named rings must use fourteen, and the remaining pair must use exactly the complementary fourteen. The checker matches the two pair lists on that condition, preserving the individual matchings. It tests the 91 layouts on each compatible palette. When those all fail, it searches directly over all partitions of the ordinary points into five triples. A successful partition can be reused for later colorings after checking the cuts again for the new starters.

## Four moving rings and four fixed points

These are the only other possible orbits of an order-three symmetry on the augmented graph. If there are $k$ moving rings, the root has $15-3k$ fixed neighbors. The colors on its edges to these neighbors are precisely the fixed colors. Each fixed color must pair moving rings in twos, since on a single three-point ring the rotation commutes with no fixed-point-free involution. If $k$ is odd, there can therefore be no fixed color and $k=5$. With two moving rings a vertex has only three possible partners in the other ring, too few for the nine fixed colors. This leaves $k=4$ when there is a fixed color.

In the four-ring case, the three fixed colors give the three perfect matchings of the four fixed points. Each such color pairs up the four moving rings and chooses one of three cyclic offsets for each ring pair. This gives 27 possible restrictions per color. There are 1,719 unordered edge-disjoint triples of restrictions. Relabeling rings, rotating ring origins and simultaneously reversing cyclic order leaves nine representatives. A common shift on all four rings fixes every invariant matching, so independent shifts of three rings suffice. Permuting the three ordinary fixed points realizes every permutation of the three fixed colors while fixing the root. It therefore suffices to assign the sorted restrictions of each representative to the three fixed colors in one order.

Once these matchings and the four root edges of the moving starters are fixed, exactly 28 edge orbits remain. The same complementary-pair enumeration applies. Each initial test layout is a partition on which the fixed colors all connect. All three rotations of its cuts are tested against each starter. The final direct search covers every partition missed by the initial list. The binary factorization on four-dimensional binary space supplies a proper test case with four fixed vertices.

## Replay

From the repository root, compile and replay one representative in either case. The `five` cases are numbered 0 through 14 and the `four` cases 0 through 8.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror cases/k15/order-three/order-three.cpp -o /tmp/wild-order-three
/tmp/wild-order-three five counts
/tmp/wild-order-three five sample
/tmp/wild-order-three four counts
/tmp/wild-order-three four sample
/tmp/wild-order-three five 0
/tmp/wild-order-three four 0
```

Replay the independent Lean enumerations with `bash verification/replay.sh order-three`. The general symmetry lemmas are included in `bash verification/graph-bounds.sh rooted-layouts`.

## When the deleted vertex moves

Deleting a point moved by the symmetry can give a K15 coloring without this symmetry. The extended checker names the prescribed point as position zero of the first ring. With five rings it keeps every possible starter at that point, giving 44 symmetry classes among 83,538 starters. With four rings the relabelings must preserve the prescribed ring, giving eleven fixed-color classes. Both searches use layouts with the prescribed point as singleton, test all three rotations of cuts against each starter and exhaust the remaining partitions when needed. Run `/tmp/wild-order-three five 0 moved` or `/tmp/wild-order-three four 0 moved` for the first case of each type.


| Moving triples in the completion | Classes with specified moving vertex | Compatible labeled choices | Choices missed by initial layouts | Direct partition searches |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 44 | 217,110,047,744 | 423,423 | 6,205 |
| 4 | 11 | 1,018,614,887,424 | 1,975,014 | 8,410 |

All 55 classes had a successful partition for every compatible choice. The source revision for these counts is `705907c`. [Verification and logs](https://github.com/NOELOO6/wild-number/actions/runs/47047342807) · [Checker at the verified revision](https://github.com/NOELOO6/wild-number/blob/705907c75708a5011226238e73978190cfadd1d3/cases/k15/order-three/order-three.cpp)
