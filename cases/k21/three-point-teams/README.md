# All invariant team partitions at K21

Every minimum proper coloring of K21 whose partner permutations preserve a nontrivial partition attains wild number **14**. With seven teams of three there are at least **972 distinct winning partitions** into triples. The same fourteen edges work on the K22 extension.

A partner permutation exchanges the endpoints of every edge of its color and fixes that color’s unmatched vertex. The partners act transitively together because every pair of different vertices shares an edge. An invariant partition therefore has equal block sizes. At K21 the possibilities are three teams of seven and seven teams of three. A partner fixes the team of its unmatched vertex and interchanges its other teams in pairs. A second fixed team would have odd order and would contain another fixed vertex. The three-team construction handles the first possibility. [Three-team theorem](../../three-teams/)

## Seven teams of three

Mark one vertex in each team. Choose a directed seven-cycle π on the teams. Move each marked vertex from team i to the group based at team π(i), leaving the other two members together. Each of the seven resulting triples takes two wild edges. Its pair of residents and its visitor recover the starting choices from the finished partition.

For a color let f be its partner involution on the teams. For a union of groups indexed by S, put T=π⁻¹(S). The original team i contributes 2·1(i∈S)+1(i∈T) vertices to the union. If the union is closed under the color then paired teams have equal counts. The four possible counts are distinct, so S and T must both be unions of f-orbits. They have the same size, hence either both include the fixed team or both omit it. A team in their symmetric difference contributes only its mark or only its two residents. Its mark must match the mark of the paired team. Call a paired team edge **active** when its two marks match.

Take the smaller side of any cut, so 1 ≤ |S| ≤ 3. Since π is a full cycle, T differs from S. A one-team side is impossible. A side of size two is one paired edge, and a side of size three is one paired edge together with the fixed team. Thus S and T must consist of **different active edges**, with the same optional fixed team. Conversely these conditions close the chosen union, since all differing team pairs match their marks and the fixed team is taken whole or omitted. Interchanging S and T proves the test is unchanged when the circle is reversed.

## Covering the circles

A color with exactly two active team edges gives a double pattern. A color with three gives a triple pattern. The seven teams support 105 possible involutions, each with three choices of double pattern and one triple pattern. Of the 360 circles up to reversal, a double pattern spoils 72 and a triple pattern spoils 168. Active edges from different colors are disjoint as *team edges*, because their two marked vertices determine a unique color.

Let A and B count the double and triple patterns in a given marking. The exhaustive check proves that every marking with A+3B ≤ 8 has a surviving circle.

| Triple patterns B | Maximum double patterns checked | Can cover all 360 circles? |
| ---: | ---: | --- |
| 0 | 8 | No |
| 1 | 5 | No |
| 2 | 2 | No |

All patterns of a given type are equivalent under team relabeling. Fix one triple if present, otherwise one double. In the empty family every circle survives. For each recursive branch count the newly covered circles for each available pattern. If the sum of the largest available gains of the allowed types is below the number of uncovered circles, discard the branch. A candidate is also impossible when substituting its gain for the last permitted gain of its type still falls short. Choose an uncovered circle and branch on the first selected pattern covering it. Remove the earlier choices and every pattern sharing an active edge with the selection. This enumerates all compatible covers within the caps. Lean checks all three rows by native evaluation. A separate Python implementation regenerates the witnesses and repeats the search. [Lean enumeration](CircleCover.lean) · [Python replay](circles.py)

Over uniform independent marks, each of the three paired team edges of a fixed color is independently active with probability 1/3. The probabilities of a double and a triple are 2/9 and 1/27. The mean score E[A+3B] is therefore 21(2/9+3/27)=7. A marking without a surviving circle costs at least nine. At least 2/9 of the 2,187 markings survive, giving 486 markings, each with a circle and its reverse. This proves the count of 972. The general lower bound gives equality.

Run `./verification/graph-bounds.sh k21-teams` from the repository root. The correspondence between graph cuts and patterns is the written argument above.
