# Extending the other thirteen-color bases

For each of the three patterns after the [four-cycle](two-cycle.md), call an outside star *good* if none of its six edges to the base uses either repeated color. Each of the two missing colors has six partners among the outside vertices. At most four outside vertices can fail to be good. Thus each missing color occurs in at least two good stars.

Mark stars using both missing colors as dual stars. The [Lean check](TwoStars.lean) gives 440, 52 and 86 possible labeled dual stars, respectively. In any full coloring avoiding a known win, one of the following three searches therefore applies.

| Mode | Hypothesis | Stars chosen |
| --- | --- | --- |
| 0 | No good dual star | Two good stars for each missing color, four distinct stars in total |
| 1 | Exactly one good dual star | The dual star and a different good star devoted to each missing color |
| 2 | At least two good dual stars | Any two of them |

There is a further [Lean check on pairs of dual stars](TwoStars.lean). For shape 2, only four unordered pairs can coexist, each with a unique possible color on the edge joining their centers. For shape 3, 198 pairs and 534 choices of that edge color survive. In both shapes the compatibility graph has no triangle, so at most two dual stars can occur. These counts use labeled base vertices and actual colors, before any symmetry reduction.

In mode 0, the search enumerates the orbits of the 225 choices of two base positions per missing color. In modes 1 and 2, the first dual star can be chosen from representatives under base symmetry. A permutation that exchanges the missing colors also exchanges the roles of the single-color stars in mode 1. In every mode the edge between each pair of chosen stars receives every compatible color, and the full set of six- and seven-vertex tests applies. Identifying equivalent seeds only renames vertices and colors. From that point there are no star restrictions. The procedure adjoins the partner of a missing color at base vertex 0 and enumerates its incident edges until a known win appears or the order reaches sixteen.

The [C++ checker](two_cycle.cpp) takes a shard index, shard count, base shape (1, 2 or 3 in the order of the [shape table](five.md)) and mode. All shards and all three modes must succeed for a conclusion about that base. A timed-out job gives no verdict.
