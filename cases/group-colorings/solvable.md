# Colorings with solvable partner group

For every odd n ≥ 3, the conjecture holds whenever the partner permutations of a minimum coloring of Kₙ generate a solvable group. It also holds for every odd coloring with a round-robin quotient of prime order, and for the corresponding even extensions. A round-robin quotient consists of p equal teams indexed cyclically, where every partner acts on their labels as x ↦ c−x for some c. Inside any exchanged team pair the matching can be arbitrary.

## Why a solvable group gives a prime quotient

The partners act transitively because each pair of vertices is an edge. Choose a maximal proper invariant equivalence relation (allow equality); the induced action on its classes is primitive. The classes have odd size since their common size divides n. Each partner fixes exactly one class. It fixes its bye’s class, and every fixed odd class contains a fixed vertex.

A nontrivial solvable primitive permutation group has a nontrivial abelian normal subgroup V, obtained from the last nontrivial term of its derived series. Normal subgroup orbits form an invariant partition, so V is transitive. An abelian transitive faithful group acts regularly, since all point stabilizers coincide and their intersection is trivial. Use V as coordinates on the classes. A partner fixing a class acts, in coordinates based there, by conjugation on V. This is an involutive automorphism with only the identity fixed. It sends v to v⁻¹. Indeed v ↦ v·f(v)⁻¹ is injective by the fixed-point condition, hence surjective, and f inverts every element in its image. The Lean proof works even when the regular normal subgroup is initially allowed to be nonabelian, and deduces commutativity. [Involutory automorphism theorem](TeamQuotients.lean)

Thus all induced partners are translations composed with inversion. The cosets of any subgroup of V form an invariant partition under all of them. Primitivity forces V to have prime order p. Its coordinates give the claimed round-robin quotient. The same coordinate argument on the original vertices proves optimality whenever the partner group has a regular normal subgroup, by the odd-group reflection theorem. [Reflection colorings](README.md)

## Three vertices per cyclic team

For any odd number p=2k+1 of cyclic teams of three, take two residents in each team and send the remaining point to the team at displacement d=k+1. Each of the p new triples uses two wild edges, which meets the lower bound. Every choice of the visitors works.

Write s(x) for the indicator that the resulting group based at x belongs to a proposed closed side. Team x contributes 2s(x)+s(x+d). If the color acts on the teams by x ↦ c−x then the two teams have equal counts on a closed side. The two binary digits can be recovered from the count, so s(x)=s(c−x) and s(x+d)=s(c−x+d). Composing the equalities gives s(x)=s(x+2d). Since 2d=1 modulo p, the side is empty or full. Lean verifies this implication for every k using periodic integer-valued indices. [Cyclic team cut theorem](TeamQuotients.lean)

## Five cyclic teams of nine at K45

Use the following fifteen triples; each digit is a team label. Randomize the nine slots independently within each team.

```text
323 434 300 424 011 300 424 313 141 004 122 220 331 411 202
```

For a fixed color the home team h has a uniform near-matching and each other paired team pair a uniform bijection. The denominator is D=9!!·(9!)²=124,439,390,208,000. Take one nonempty side of rows omitting the last row and write its team counts as u₀,…,u₄. It can be closed only when uₕ₊₁=uₕ₋₁=a and uₕ₊₂=uₕ₋₂=b with indices modulo five. Let H(j) be (j−1)!! for even j and j!! for odd j, with H(0)=1. The number of matchings closing this side is

$$H(u_h)H(9-u_h)\,a!(9-a)!\,b!(9-b)!.$$

Summing over the 16,383 candidate sides gives 2,488,444,416,000 for each home. Each home has nine colors. The resulting union bound is 33,335/37,044, leaving a positive fraction of winning assignments. [Lean side count](FiveTeams45.lean)

## Completing the orders

A quotient with singleton teams is the round-robin coloring. Three teams of any odd size are already covered. For composite odd n < 53, a prime quotient with larger teams falls under the three-vertices-per-team construction, the five-team results at K25 and K45, or the unrestricted results at K35 and K49. To see the list is complete, if p≥5 and team size is odd and at least five, the only products below 53 are 25, 35, 45 and 49. All n ≥ 53 are covered by the unrestricted theorem. Restoring a deleted vertex preserves the odd witness. [Three teams](../three-teams/) · [Five teams at K25](../k25/five-teams/) · [Unrestricted orders](../../README.md#results-by-graph-size)

Run `./verification/graph-bounds.sh group-colorings` for the cyclic cut lemma, the regular-group automorphism calculation and the K45 certificate. The group action reduction and the assembly of orders are written proofs.
