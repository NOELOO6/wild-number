# Five teams of five at K25

Every minimum proper coloring of K25 whose partner permutations preserve a nontrivial partition has wild number **17**. The only possible partition has five teams of five. On K26 the same result holds if one deletion has this property. The proof chooses seven triples and a four-set. It fixes the ordering in one team and still succeeds for at least **34,464/216,000** of the independent orderings in the other four teams.

## The quotient and the drawing

Each color fixes its unmatched vertex’s home team and pairs the other teams in twos. A second fixed team would have odd size and require a second unmatched vertex. For each possible home h there are three ways to pair the other four labels, giving 15 quotient types. Exactly five colors have each home. Each team pair is exchanged by exactly five colors, since its 25 edges are partitioned into five-edge bijections. The integer multiplicities satisfying these equations give 513 vectors and 13 orbits under team relabeling. The Lean checker enumerates all triples of nonnegative counts summing to five for each home, discards any team edge exceeding its capacity, and checks that the 13 listed orbits cover all 513 possibilities. [Representatives, chosen home and bounds](profiles.txt) · [Lean checker](FiveTeams25.lean)

After relabeling the teams use the following rows, with entries indicating the team of each vertex. The five occurrences of each team are its five distinct slots.

```text
200   044   211   121   013   322   404   3433
```

For a color of quotient type t and a specified near-matching m in its home team, let P(t,m) be the number of failed pairs of cross-team bijections. The denominator is (5!)²=14,400. A nontrivial cut has exactly one side which omits the four-set, hence 127 candidate sides. For each side, test closure under the home matching and the two bijections. Count a pair of bijections once if even one side passes all three tests. Lean computes the 15 by 15 price table from these cuts.

## Choosing one team’s ordering

For a given multiplicity vector choose the home label h in the certificate. Fix the assignment of its five points to the slots and assign the points in each other team independently and uniformly. A color with home different from h retains a uniform home matching and two uniform independent cross-team bijections. Even for a pair involving h, the unrestricted ordering at the other end makes its bijection uniform. In denominator 216,000 this color’s contribution to the failure bound is the sum of its 15 prices.

The five colors with home h use every internal edge in that team exactly once. They give a near-factorization of K5. The checker considers the three possible matchings at each of the five byes, rejects repeated edges, and finds all six labeled near-factorizations in the orbit of the cyclic one. Assign each of the five bye colors its quotient type with the prescribed multiplicities. For every such assignment, the checker finds one of the 120 orderings at h for which the sum of the failure probabilities of **all 25 colors** is at most 181,536/216,000. The contribution of a home color after fixing the ordering is 15 times its single applicable table entry in this denominator. [Full enumeration and price checks](FiveTeams25.lean)

The union bound now gives the stated fraction of successful exterior orderings. A tree in each of the seven triples and in the four-set uses 7·2+3=17 edges. The general lower bound proves equality. Partner transitivity forces all blocks of an invariant partition to have the same size, since any pair of vertices is interchanged by one color. Thus five teams of five exhaust the nontrivial partitions at this order.

Run `./verification/graph-bounds.sh k25-teams` from the repository root. Lean’s native evaluator verifies the local factorization catalogue, the quotient coverage and all 13 probability bounds. The passage from the price table to graph connectivity is the counting argument above.
