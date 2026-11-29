# Reflection colorings of finite odd groups

Let the vertices be the elements of a finite group G of odd order n ≥ 3. Color the pair {x,y} by the unique c with y = c x⁻¹ c. Every such coloring attains the conjectured wild number, as does its canonical extension to n+1 vertices. This includes nonabelian groups.

For each c the partner map is an involution. The equation for an edge is equivalent to (x⁻¹c)² = x⁻¹y. If n=2k+1, the square map and the power map a ↦ aᵏ⁺¹ are mutual inverses by Lagrange’s theorem. Thus the partner is unique for each edge, and c is the unique vertex left unmatched by color c. Lean checks these identities for any group of exponent dividing 2k+1. [Partner identities](OddReflections.lean)

The proof of optimality divides by group order.

- For n ≥ 53 use the unrestricted theorem. For cyclic G, the edge color is the midpoint of the two endpoints, giving the round-robin coloring up to relabeling. [Unrestricted range](../../README.md#results-by-graph-size) · [Cyclic construction](../regrouping/CyclicOrders.lean)
- If G has a quotient of order three, the fibers are three equal teams. In the quotient the partner of x has label 2q(c)−q(x). Consequently the home team is fixed and the other two teams are interchanged, so the three-team theorem applies. [Partner identities](OddReflections.lean) · [Three-team proof](../three-teams/)
- Every odd multiple of three below 53 has such a quotient. For orders 3, 9 and 27 this follows from the existence of an index-three normal subgroup in a nontrivial finite 3-group. At orders 15, 21, 33, 39 and 51 the Sylow subgroup for the larger prime is normal, with quotient of order three. At order 45 the Sylow 5-subgroup is normal and the quotient of order nine has a quotient of order three.
- The composite odd orders below 53 coprime to three are 25, 35 and 49. The unrestricted results cover 35 and 49. A noncyclic group of order 25 is the additive plane over the field of order five. The explicit 17-edge witness works for the coordinatewise sum coloring. Multiplication by two relabels the midpoint colors as sums. [K35](../absorption/two-block-sources.md) · [K49](../absorption/marked-components.md) · [Verified plane witness](GroupExamples.lean)

The original general lower bound gives equality in each case. Restoring the missing vertex links it to each color’s unique bye and preserves the witness. The classification by order and the application of the three-team theorem are written arguments. Lean verifies the plane result end to end at both K25 and K26.

The conclusion extends to every odd coloring with solvable partner group, including colorings with arbitrary matchings inside the fibers of a prime round-robin quotient. [Solvable group theorem](solvable.md)

## Binary translation colorings

For the complete graph on the vectors of a binary vector space, give each edge its nonzero vector difference as color. For every dimension d ≥ 2 the full coloring and every one-vertex deletion attain the conjecture. Translation takes the deleted vertex to zero while preserving all colors. For d=2,3 use the known small orders. For d=4, the nonzero vectors form a Steiner coloring since the pairs x,y complete to the triples {x,y,x+y}. For d=5 the explicit 21-edge witness verifies K31 and K32. For d ≥ 6 both orders lie in the unrestricted range. [Steiner colorings](../k15/steiner/) · [Binary witness and restoration](GroupExamples.lean)

Run `./verification/graph-bounds.sh group-colorings` from the repository root. The group identities use Lean’s ordinary kernel. The K25 and K31 witnesses, including legality and connectivity in every color, use Lean’s native evaluator.

On a projective line over an odd finite field of order greater than three, fixed-point-free projectivities cannot form a partner palette. The finite-sum proof is checked in Lean. [Proof and geometric reference](projective-line/)
