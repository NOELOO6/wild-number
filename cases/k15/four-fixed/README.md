# Involutions fixing four vertices

Fix a completed K16 coloring whose colors are permuted by an involution with four fixed vertices. It exchanges the other twelve vertices in six pairs, called rings here. There are three fixed colors. Their edges on the four fixed vertices are the unique one-factorization of K4. Permuting the three neighbors of a prescribed vertex of K4 realizes every permutation of the three colors.

Every ring has an internal edge of one fixed color. Each of its other two fixed colors must join the ring to another whole ring. Consequently the three fixed colors on the six rings form a degree-two multigraph. Its components have lengths 6, 4+2, 3+3, or 2+2+2. Edges around each cycle are properly colored with three colors. At a vertex, the missing color is the internal edge of that ring. Each edge between rings joins their two positions straight across or crossed. Renaming the two positions at a ring flips both incident orientations. On each cycle only their xor remains; the two parallel edges of a 2-cycle must have opposite orientations. When a moving point is prescribed, its ring is marked. Flipping every ring of its component fixes all three matchings, so its particular position yields no further distinction.

| Cycle lengths | Fixed deletion | Exchanged deletion |
| --- | ---: | ---: |
| 6 | 8 | 14 |
| 4+2 | 8 | 18 |
| 3+3 | 3 | 4 |
| 2+2+2 | 3 | 4 |
| Total | 22 | 40 |

Lean independently enumerates all 331 invariant perfect matchings on the twelve moving vertices. Exactly 59,580 unordered, edge-disjoint triples cover all six internal edges. For each deletion type the certificate relabels the listed pictures and checks that their union covers this full set. The relabelings fix the marked point when required. This classifies the fixed colors; the other twelve colors still have to be treated. Replay with `bash verification/replay.sh four-fixed-frames`. [Lean certificate](FourFixedFrames.lean) · [Generate the frames](fixed_frames.py)

## When the four fixed points meet two whole rings in every moving color

**Every prescribed deletion in this subclass has wild number ten.** It suffices that at least five of the six pairs of moving colors have the two-ring property. Each ring has four incident fixed-to-ring edge orbits. Five two-ring columns give even degrees on every ring, forcing the sixth column to have even degrees as well. Its four attachments therefore occupy two whole rings.

The completed check exhausted all 265 derangements in every frame. For a fixed deletion it covered 90,624 exterior covers and 3,825,205,248 labeled completions across the 22 frames. For an exchanged deletion it covered 154,304 covers and 6,344,146,944 labeled completions across the 40 frames. Ten fixed-deletion frames and eighteen exchanged-deletion frames admit no completions of this type. A bank of 512 partitions per frame sufficed. These counts apply to the stated attachment condition. A general four-fixed coloring can also use three or four rings in one column. [All six completed jobs](https://github.com/NOELOO6/wild-number/actions/runs/47052700682)

In this subclass, each moving color sends all four fixed vertices into two whole rings. Choose fixed vertex 3 as an anchor. Name a moving pair of colors by the ring reached from the anchor and choose its representative to meet position zero in that ring. The other occupied ring is then a derangement of the six ring names. Indeed, each ring has eight edges to fixed points. A color pair meeting the ring uses four of these edges, so it occurs once as the first ring and once as the other ring.

Write $a(r)$ for the fixed vertex sharing the first ring with the anchor. The other two fixed vertices occupy the second ring. Avoiding repeated edges forces $a$ to be constant along every cycle of the derangement. Conversely this suffices for all fixed-to-moving edges to be used exactly once. Each cycle independently chooses one of the three fixed partners.

In each representative color the other four rings must form a simple four-cycle. A same-ring edge would be fixed by the involution. Two edges between the same two rings would be reflections of each other, which would put the same edge in both moving colors. The checker tries the three four-cycles and both position choices at each vertex. For each compatible set of four exterior edge orbits there are four individual matching choices after fixing $a$: two orientations on the cycle and two placements in the second occupied ring. The six sets must cover all 24 available exterior orbits once. The procedure tests the pair-of-blocks connectivity criterion on partitions of the fifteen surviving vertices. An unresolved palette makes the checker fail. [Completion checker](two-rings.cpp)


## Separating exterior edges from edges incident to the fixed points

Each moving color uses four edges entirely on exchanged rings. Its reflected partner uses their four mates. A compatible pair of colors therefore occupies four signed edges of the six-ring graph. They are distinct as unsigned edges: joining two rings twice in one matching would require opposite endpoints at both rings, giving the same orbit twice. Each ring has degree at most two in this graph. For every four-edge candidate the program tries all sixteen ways to choose positions, retaining precisely the realizations using eight distinct vertices. The four remaining moving vertices must be matched to the four fixed vertices. There are at most 24 assignments, and fixing the position reached by vertex 3 chooses one representative per reflected pair.

The three fixed colors leave 24 exterior edge orbits. An unordered partition into six feasible four-edge subsets specifies all exterior orbits of a completion. For each part, group the remaining choices by the four fixed-point-to-ring assignments. Their masks must be disjoint across the six parts. All actual matchings within each such selection are retained. A winning partition shared by every remaining variant certifies that whole family. If a palette escapes the 512 sample layouts, the program searches the complete list of five-triple partitions.

A part whose four fixed points use three rings has two singly occupied rings. A part using four rings has four singly occupied rings. Counting the six incoming colors at each ring shows that the singly occupied incidences sum to even at every ring (there are four incidences per ring in total). Thus exactly one exceptional part is impossible. With exactly two exceptional parts, their sets of singly occupied rings coincide. The checker exhausts four regular parts in increasing order and every split of the remaining eight orbits into two exceptional parts. An independent dynamic program counts all exterior covers by the number of exceptions, including those with three through six. An exterior count alone does not certify connectivity. [Exterior checker](exterior.cpp) · [Independent census](exterior-count.cpp)


**Four of the six moving color pairs having two-ring attachments suffice for every deletion.** The only additional possibility has exactly two exceptional pairs. Across the 22 fixed-deletion frames the checker exhausted 7,258,624 exterior covers with two exceptions. Across the 40 exchanged-deletion frames it exhausted 12,988,032. Every count matched a separate dynamic program. All compatible palettes were certified by the 512 layouts in their frame. The fixed-deletion checks required 160 fixed-attachment assignments to be split into individual variants; the exchanged-deletion checks required 31. [All frame verdicts](https://github.com/NOELOO6/wild-number/actions/runs/47053844889)


**Three of the six moving color pairs having two-ring attachments also suffice.** For exactly three exceptional pairs, all 279,366,272 fixed-deletion exterior covers and 504,177,312 exchanged-deletion covers agreed with the independent counts. Every palette had a winning partition in the frame's list. The searches refined 6,894 and 3,113 complete attachment assignments, respectively, to individual variants. [All 62 frame verdicts](https://github.com/NOELOO6/wild-number/actions/runs/47054153646)

**Two of the six moving color pairs with two-ring attachments suffice for every prescribed deletion.** The four-exception search completed all 22 fixed-deletion frames and all 40 exchanged-deletion frames. In every frame the exterior-cover count matched the separate census and every compatible coloring passed the layout checker. The totals are 6,731,678,656 fixed-deletion exterior covers and 12,201,842,208 exchanged-deletion exterior covers. Five and six exceptions remain open in this classification. [All 62 frame verdicts](https://github.com/NOELOO6/wild-number/actions/runs/47056913224)


For exactly five exceptions, the first four marked frames have now passed independently. Fixed deletions in frames 0 and 6 and moving deletions in frames 0 and 6 each had 4,044,566,016 exterior covers. The numbers of assignments tested individually were 2,516 and 1,164 for the fixed frames and 2,896 and 2,167 for the moving frames. Other five-exception frames remain open. [Four-frame pilot](https://github.com/NOELOO6/wild-number/actions/runs/47082101882)

A second independent comparison covers fixed deletions in frames 1, 2 and 3 and moving deletions in frame 7. Their five-exception cover counts were 4,044,566,016, 4,317,053,824, 4,281,742,208 and 4,044,566,016, respectively. The checker reached 4,734, 7,167, 4,847 and 1,601 variant-level assignments. The eight marked frames across both runs leave 54 five-exception frames outstanding. [Four additional frames](https://github.com/NOELOO6/wild-number/actions/runs/47092775509)

The moving deletion in frame 2 also passed at five exceptions. The checker covered all 4,317,053,824 exterior covers counted independently and reached 4,353 variant-level assignments. This gives nine verified five-exception frames. [Frame 2 checker log](https://github.com/NOELOO6/wild-number/actions/runs/47107538963/job/144257275536)

The moving deletion in frame 1 also passes at five exceptions. The solver covered all 4,044,566,016 exterior covers in the independent census and checked 3,949 individual variant assignments. Ten of the 62 marked frames are now reconciled. [Frame 1 checker log](https://github.com/NOELOO6/wild-number/actions/runs/47107538963/job/144257275355)
