# Rotations of order three on K15

Suppose a color-permuting symmetry of order three moves all fifteen vertices. Its five orbits are rings of three. Add the sixteenth vertex as the prescribed singleton. The five color orbits are named by the rings containing the mates of that singleton.

There are 91 useful layouts preserved by the rotation. One uses the five whole rings. For each choice of three rings there are nine ways to group those nine points by taking one from each ring at three cyclically related offsets. Keep the other two rings as triples. Each layout has five disjoint triples covering every ordinary vertex.

If a color disconnects a layout, it closes a union of two of its six blocks, counting the singleton as one block. Indeed the sides of a closed cut have even size, and all six blocks have odd size. Taking the side with fewer blocks leaves two. The color closes such a union exactly when it is the union of two or three edges of its perfect matching. Two drawn edges within each triple therefore suffice whenever all these cuts are crossed. [Graph cut criterion](../../k16/rainbow-six/BlockCutTest.lean)

## Fifteen matching cases suffice

Choose a starter from each color orbit by taking the matching that pairs the root with position zero on its ring. Rotating a starter gives the other two colors. Its eight edges belong to different edge orbits. To enumerate all starters, fix the root edge, take the least unmatched vertex and branch on every still-unmatched partner whose edge orbit is unused. There are 83,538 choices for each named ring.

The three rotations of each starter block the same subset of the 91 layouts. If the five starters collectively block all 91, one must block at least 19. Name a starter losing the largest number of layouts first. Of the 83,538 possibilities, 9,342 meet the threshold. Relabel the other four rings, shift their independent origins and optionally reverse cyclic order on all five rings. These transformations fix the first starter's root edge and preserve the 91 layouts. They partition the 9,342 possibilities into fifteen classes. The representatives block between 19 and 59 layouts.

## Verification of each case

Fix one representative. The other starters can block at most as many layouts and must avoid its eight edge orbits. Once the four remaining root edges are removed, exactly 28 ordinary edge orbits remain. A pair of starters on the next two named rings must use fourteen, and the remaining pair must use exactly the complementary fourteen. The checker matches the two pair lists on that condition, preserving the individual matchings. It tests the 91 layouts on each compatible palette. When those all fail, it searches directly over all partitions of the ordinary points into five triples. A successful partition can be reused for later colorings after checking the cuts again for the new starters.

From the repository root, compile and replay one representative as follows. Indices range from 0 through 14. The sample independently constructs the cyclic coloring of the integers modulo fifteen and checks its orbit coverage and a working partition.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror cases/k15/order-three/five-rings.cpp -o /tmp/wild-five-rings
/tmp/wild-five-rings counts
/tmp/wild-five-rings sample
/tmp/wild-five-rings 0
```

The reduction and starter census are checked. The [hosted search](../../../.github/workflows/order-three-k15.yml) runs the fifteen completion cases separately. A rotation fixing ordinary points leads to a different case.
