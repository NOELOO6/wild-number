# Two repeated colors forming a four-cycle

**Ten wild edges suffice whenever six vertices use thirteen colors and the two repeated colors form an alternating four-cycle.** The exhaustive C++ replay covered all 20 configurations of the four distinguished outside vertices. It generated 2,847,677 labeled ten-vertex seeds. After identifying equivalent seeds within each configuration, it tried 486,601 representatives. None extends to eleven vertices while avoiding the six- and seven-vertex tests below. [Four-shard verification at commit 7e34797](https://github.com/NOELOO6/wild-number/actions/runs/47020301265)

| Shard | Labeled ten-vertex seeds | Representatives within configurations | Eleven-vertex extensions |
| --- | ---: | ---: | ---: |
| 0 | 1,007,258 | 136,526 | 0 |
| 1 | 1,312,953 | 202,982 | 0 |
| 2 | 174,026 | 85,332 | 0 |
| 3 | 353,440 | 61,761 | 0 |

Among the [four two-repeat patterns](five.md), take the one where colors 0 and 1 form an alternating cycle on vertices 0 through 3. Use the same lexicographic edge-color numbering as in the [one-repeat case](one-repeat.md), giving edges 02 and 13 color 1. Colors 6 and 9 are absent from the base. The following search uses the preceding fourteen-color result as a pruning rule.

Call an outside star good for this enumeration if none of its six edges to the base uses color 0 or 1. At most four outside vertices can fail this condition. Each matching has only the partners of vertices 4 and 5 still to supply, for four incidences across both matchings. Each absent color has six distinct outside partners, so at least two of these partners are good for each absent color.

The single-star check enumerates legal good stars carrying an absent color. If a six-set uses at least fourteen colors, the earlier result already guarantees a solution. If a seven-set passes the endgame tests, that also guarantees a solution. Among the 6,496 stars that remain, none carries *both* absent colors. Consequently we can mark four distinct good outside partners, two for each absent color.

There are 15 ways to choose the two base positions for each color, giving 225 pairs of choices. Permuting the base and interchanging the absent colors reduces them to twenty classes. The [program](two_cycle.cpp) checks coverage of the 225 possibilities. In each class it enumerates all compatible stars and allowed joining colors. It identifies ten-point seeds under only the base symmetries preserving the selected positions together with their colors. Each seed is then extended by naming an outstanding matching partner at vertex 0, trying every proper color on the new edges and checking every new six- and seven-set. The recursion ends at sixteen vertices or on exhaustion of the coloring choices. The word “good” describes only the four stars chosen in the initial enumeration. Every subsequent vertex is unrestricted.

The manual workflow **Check the alternating four-cycle K16 search** runs all twenty classes in four jobs. The two integer arguments of the executable specify the shard index starting at zero and the total number of shards. All indices must be run with the same shard count. The search uses ordinary C++17 and asserts the single-star counts, the symmetry of the pair color masks, and coverage of the position choices.
