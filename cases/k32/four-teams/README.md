# Four invariant teams of eight at K32

Every minimum coloring of K32 whose perfect matchings permute four teams of eight has wild number **21**. Any prescribed vertex can serve as the singleton. Deleting it gives the same result on K31. After choosing the root-team arrangement below, at least **1/20** of the independent arrangements of the other teams work. [Universal lower bound](../../../verification/exact/UniversalLower.lean)

Number the singleton's team zero. The `32` characters of the string below give the team at each slot, in the order singleton, quadruple, then nine triples. A tree in each nonsingleton block uses 21 edges.

```
0 3222 133 300 103 300 121 103 222 112 013
```

A quotient involution on four teams is an identity, a single transposition or a double transposition. Seven colors fix each team and eight exchange each prescribed pair. Let the identity count be `a`. Complementary single transpositions have the same multiplicity since their pair totals share the same double transposition. Write their three multiplicities as `x ≥ y ≥ z`, using the freedom to number the nonroot teams. Their double transpositions occur `8−x, 8−y, 8−z` times. The equation `a+x+y+z=7` leaves 31 profiles. [Four-team count at K16](../../k16/four-teams/)

The seven colors fixing team zero form a one-factorization of its 28 internal edges. Order its eight vertices starting with the singleton. Testing edge-disjoint matchings in order of the mate of vertex zero gives 6,240 labeled factorizations. They fall into seven orbits under permutations fixing zero. For each representative and profile, assign the four possible quotient types fixing zero to its seven local matchings in every way consistent with the multiplicities. This gives 33,089 cases.

Fix an ordering for team zero and randomize the other three teams independently. For a moving color all exchanged-pair bijections and all internal matchings in fixed teams are uniform and independent, since the partner of the root team still has a free ordering. For a color fixing team zero, first merge the blocks joined by its prescribed root-team matching and remove its eight used ports. The other three teams have the same uniform law on their quotient orbits.

For a subset of the resulting blocks, each fixed team contributes the number of perfect matchings on its slots. An exchanged pair contributes a factorial when both sides have the same number of slots, and zero otherwise. Their product counts all matchings on this subset. Subtract the matchings in which the component of its least block is a proper subset, using the connected count on that component and the unrestricted count on its complement. This gives the exact chance that a single color disconnects the layout.

In every case at least one of 256 supplied root-preserving permutations gives total failure probability summed over colors at most `19/20`. The union bound gives the stated success probability. Lean recomputes the component counts and tests the 33,089 cases by native evaluation. The Python replay separately enumerates the orbits and repeats the exact calculation. [Lean certificate](FourTeams32.lean) · [Python replay](verify.py)

Run `./verification/graph-bounds.sh k32-four-teams` from the repository root.
