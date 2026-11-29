# Projective partners on 33 vertices

If the partner of every color acts by a projectivity on the line over the field of 32 elements in a common labeling, then **22 wild edges suffice** on K33, and on its K34 extension. The same holds if the partners are semilinear, since the field automorphism group has odd order five and every partner is an involution.

Use the field defined by X⁵+X²+1. This polynomial has no linear factor, and its remainder modulo the unique irreducible binary quadratic X²+X+1 is 1, so it is irreducible. Label the projective points by the 32 field elements and infinity. Squaring permutes the field, hence each projectivity has a unique matrix representative of determinant one. The 1,023 nonidentity involutions have the form

$$\begin{pmatrix}1+st&s^2\\t^2&1+st\end{pmatrix},\qquad (s,t)\ne(0,0).$$

Indeed the trace is zero by the characteristic polynomial, and writing the two off-diagonal entries as squares gives the displayed diagonal. Two partners of different colors disagree everywhere. At an ordinary edge, agreement would give it two colors. At a fixed point it would give the same vertex two byes.

## A family of 496 partitions

An order-three determinant-one matrix has trace one. Write its diagonal as a,a+1, its upper right entry as b, and its lower left entry as (1+a(a+1))/b. The numerator is nonzero since the field has no nontrivial cube root of unity. Inversion interchanges the diagonal entries, leaving the other entries unchanged. Take one of a and a+1, and all 31 nonzero b. The resulting 496 permutations consist entirely of 3-cycles. Use their cycles as eleven wild triples, with two tree edges per triple.

For each layout record the projective partners it fails to connect. Contract its eleven triples and add the edges of one partner to test connectivity. The finite checks give the following incidence counts. [Lean field arithmetic, connectivity and incidence checks](Projective33.lean)

- Every layout fails for exactly 33 partners.
- Each possible partner fails in exactly 16 of the 496 layouts.
- Every two different partners disagreeing at all 33 points fail together in at least one layout.
- For every row of 33 failed partners there is a second, explicit partition into eleven triples connecting **all 33**. The checker transports a fixed partition along a 33-cycle obtained from two partners in the row and tests every partner again.

Now take the actual palette of 33 colors and let kᵢ count its failures on layout i. If any kᵢ=0, that layout works. If any kᵢ=33, its second layout works. In the remaining case each kᵢ is between 1 and 32. The partner degrees give Σkᵢ=33·16=528. Pair coverage gives Σkᵢ(kᵢ−1) ≥ 33·32=1,056. But kᵢ(kᵢ−1) ≤ 32(kᵢ−1), whose sum would be only 32(528−496)=1,024. This contradiction proves the claim. The general lower bound gives equality.

Run `./verification/graph-bounds.sh projective-k33`. Lean’s native evaluator verifies the finite checks. The matrix parametrizations and the application of the incidence count to arbitrary palettes are the written proof above.
