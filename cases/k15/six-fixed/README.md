# Six fixed vertices under an involution

A reflection of a completed K16 coloring can fix six vertices and exchange five pairs. Keep a fixed vertex as the prescribed singleton. In the explicit coloring below, **all 920 partitions into five triples preserved by the reflection fail**, although a partition using ten wild edges succeeds. Lean verifies the proper coloring, its color-permuting symmetry, its six fixed vertices, the failed cuts, and the exact wild number of its K15 deletion. [Coloring and Lean proofs](SixFixedTrap.lean)

Every fixed ordinary point must belong to a fixed triple in a reflection-invariant partition. Such a triple contains either three fixed points or one fixed point and a whole exchanged pair. A triple of three fixed ordinary points with the singleton forms a four-set. Its complement within the six fixed points is a pair, and the color of that pair closes the four-set. For any color-permuting symmetry, removing two fixed vertices from the fixed set leaves a closed set for their edge color. [General fixed-edge theorem](../../one-extra/FixedVertexBound.lean)

There are 120 invariant partitions with each of the five fixed ordinary vertices joined to an exchanged pair. There are 800 with a triple of three fixed points. The checker generates the partitions directly by choosing the triple containing the least unassigned point. Its reflected triple must either coincide with it or be a disjoint block. The remaining points follow the same rule. In each case a union of two blocks is closed by a matching in the displayed palette. The successful partition is verified by the graph-level cut theorem. Replay with `bash verification/graph-bounds.sh rooted-layouts`.

This example leaves open the full class of involutions with six fixed points. It rules out restricting that search to partitions that share the symmetry.

## Reduction to 140 fixed-color frames

Label the six fixed points 0 through 5, with 5 as the fixed auxiliary vertex. The colors fixed by the involution are exactly the five colors going from 5 to the other fixed points. Their matchings on these vertices form a one-factorization of K6. There are six such factorizations when colors are named at vertex 5, and permutations of the other five points identify them all. Write those points as integers modulo five. Fixed color $c$ pairs 5 with $c$, $c-1$ with $c+1$, and $c-2$ with $c+2$.

Each exchanged pair of moving vertices has a fixed color on its internal edge. A fixed-color matching must also pair the five exchanged pairs either internally or with other whole pairs. Since five is odd, it uses at least one internal edge. There are just five internal edges and five fixed colors, so each uses exactly one. Label the exchanged pair with the name of this color. For color $c$, match the other four pairs in one of three ways and choose one of two relative orientations on each matched pair. This gives twelve possibilities per color. Exactly 37,248 choices of the five restrictions are edge-disjoint.

The permutations $x\mapsto ax+b$ on the five labels, with $a\ne0$ modulo five, preserve the fixed-point factorization while renaming its colors. The moving pairs can also be flipped independently. Flipping all five at once preserves every fixed-color restriction. These relabelings leave 140 fixed-color frames. The generator checks the six fixed-point factorizations, the validity of the relabelings and coverage of all 37,248 frames. [Frame generator](fixed_frames.py)

## Completing a frame

There are forty two-edge orbits outside the fixed colors. A moving color and its reflected partner use eight of these orbits. Its starter is the matching pairing vertex 5 to the first position of its named moving pair. Take the least unmatched vertex and try every partner whose edge orbit is still free. Starters with the same eight orbits have identical compatibility with the other colors. All their individual matchings are retained.

Fix the first starter's orbit set. For each pair of the other four starters, its two orbit sets must be disjoint, and the two pairs must occupy exactly complementary orbits outside the first set. For each such cover the checker tests up to 128 layouts. If one works for every possible matching in every orbit set, it covers them together. Otherwise the checker enumerates the individual matching variants. For a palette missed by the list, it directly searches every five-triple partition with the prescribed singleton. The direct test checks that all fifteen perfect matchings cover the 120 edges exactly once. For the first three orbit sets of the first frame, separate enumeration of all twelve individual first matchings gives the same 849,813,504 labeled completions. [Completion checker](six-fixed.cpp)

Replay one full frame from the repository root with the following commands. Singleton 5 is the fixed case. For a moving singleton, use 6, 8, 10, 12 or 14, one position in each exchanged pair. The involution identifies the two positions in a given pair.

```sh
python3 cases/k15/six-fixed/fixed_frames.py > /tmp/six-fixed-frames.txt
g++ -std=c++17 -O3 -Wall -Wextra -Werror cases/k15/six-fixed/six-fixed.cpp -o /tmp/six-fixed-check
/tmp/six-fixed-check /tmp/six-fixed-frames.txt 0 0 5
```

## A prescribed moving vertex needs 108 frames

If the deletion lies in an exchanged pair, the auxiliary vertex used to enumerate the fixed K6 can be any of its six vertices. Enumerating the 720 vertex permutations of that K6 shows that the permutations preserving its factorization induce **all 120 permutations of the five fixed colors**. Each color also labels the exchanged pair on which it occurs. Name the pair containing the prescribed point first and choose its phase to put the point at vertex 6. The allowed color permutations now form the 24-element stabilizer of this pair. Independent flips of the four other pairs give sixteen phase choices. These 384 actions cover all 37,248 fixed-color frames from 108 representatives while preserving the prescribed vertex. A relabeling is required to preserve the factorization and the marked point; its action on the unmarked fixed auxiliary vertex is unrestricted.

Use `python3 cases/k15/six-fixed/fixed_frames.py moved` to generate these frames and pass singleton 6 to the checker. The `moved` workflow input runs all 108 cases.
