# Odd-field projective lines cannot carry a partner palette

Let $F$ be a finite field of odd characteristic with $|F|>3$. There is no one-factorization of the complete graph on the projective line $F\cup\{\infty\}$ in which every partner map is a projectivity. This rules out projective partner groups in the natural actions at K20, K26, K28, K32, K38 and K44. The equivalent geometric obstruction is known from work of Aguglia and Giulietti on blocking every secant of a conic. The proof and ordinary-kernel Lean formalization here use finite field sums. [Aguglia and Giulietti, Lemma 2.1](https://doi.org/10.1007/s10623-005-6131-9) · [Lean theorem](OddField.lean)

A fixed-point-free projectivity swapping $b$ and infinity has the form
$$p_b(x)=b+d_b/(x-b)\qquad(d_b\ne0).$$
Indeed a matrix with nonzero lower-left entry can be scaled to make that entry one. Its upper-left entry is $b$ and its lower-right entry is $-b$, as follows from its images of infinity and $b$. Invertibility gives the nonzero displacement. Every color has a different $b$, and all $b$ occur. In the row at a finite $x$, replace the infinity in column $b=x$ by $x$. This makes the row a permutation of $F$.

Put $K_{xb}=1/(x-b)$ for $x\ne b$ and zero on the diagonal. Each row of $K$ is a permutation of $F$. Both its sum and its sum of squares vanish, since there is a nonzero scalar whose square differs from one. The first moment of the completed partner row gives $Kd=0$. For $x\ne z$, partial fractions give
$$\sum_b K_{xb}K_{bz}=-2K_{xz}^2.$$
Indeed away from $x,z$ the product is $K_{xz}(K_{xb}+K_{bz})$, and the two exceptions subtract one square each. The diagonal case follows from the zero square sum. Multiplying by $d_z$ and summing gives $\sum_b K_{xb}^2 d_b=0$.

Next square $\sum_b K_{xb}d_b=0$. When $b,c,x$ are distinct, use $K_{xb}K_{xc}=K_{bc}(K_{xb}-K_{xc})$. Each of the two resulting full double sums vanishes by $Kd=0$ and skew symmetry. The corrections at $b=x$ and $c=x$ also vanish by the preceding square-kernel identity. The correction at $b=c$ leaves $\sum_b K_{xb}^2d_b^2=0$.

Equating the second moments of the original and permuted row now gives $2(\sum_b d_b-d_x)=0$ for every $x$. Thus every $d_x$ has the same value, which is itself the sum of those values. The sum of a constant over a finite field is zero. This contradicts $d_x\ne0$. At order three the square sum used in the proof need not vanish.

Lean's `no_factorization` takes fixed-point-freeness and pairwise edge-disjointness of the displayed projective maps and derives a contradiction. Replay with `./verification/graph-bounds.sh projective-line`. The theorem uses no native certificate or external computation.
