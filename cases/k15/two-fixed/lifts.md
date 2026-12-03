# Which projected covers lift to colorings?

For a two-fixed-vertex involution, fixing both stars and all the projected rows gives an exact answer to two questions. Does a compatible one-factorization exist, and how many are there? The criterion works for any number $m$ of moving vertex pairs. The labels of the vertices and the colors at the first fixed vertex stay fixed throughout.

Let $A$ be the number of color pairs whose two spokes use the same ring. Assume the prescribed spokes give each axis a full star, use distinct endpoints in every row, and satisfy the fixed-color convention. Each row projects to a simple graph. Its degree at a ring is two minus the number of its spokes there. The $m$ rows together use every edge of $K_m$ exactly twice.

Construct a multigraph $D$ with one vertex per nonempty path or cycle component of an individual projected row. Each edge of $K_m$ joins the two components in which it occurs. Parallel edges are retained. Let $c$ count the components of $D$. **The number of labeled lifts is either zero or**
$$2^{\binom m2-m+A+c}.$$
A parity test on each component decides which value occurs.

## Computing the charges

Label the two endpoints of each ring by zero and one. For an exterior edge, let its phase be the xor of its endpoint labels. This phase distinguishes the two possible orbits of edges between the same rings under the involution.

* On a projected cycle of length $L$, the xor of its edge phases must be $L\bmod 2$. At each ring the matching uses opposite endpoints. Once the edge phases are fixed, either choice of endpoint on the first edge uniquely propagates around the cycle. Both choices work precisely when the parity equation holds.
* On a path of length $L$, the spoke at each end determines which endpoint remains free. The required xor is $(L-1)\bmod 2$ plus the xor of the two spoke labels, with addition modulo two. The $L-1$ internal rings use opposite endpoints. A compatible phase sequence lifts uniquely.

Use these required xors as initial charges on the vertices of $D$. For each edge of $K_m$, choose one occurrence as first. Its second occurrence must use the opposite phase, since the two color pairs must cover different edge orbits. Toggle the charge at this second occurrence. There is now a single binary variable per edge of $D$ contributing to the incidence sum at both ends.

**A lift exists exactly when the adjusted charges sum to zero on each connected component of $D$.** Necessity follows by summing its vertex equations. For sufficiency choose arbitrary values off a spanning tree, then satisfy each leaf equation by its parent edge. The final root equation follows from the total parity. Lean proves this characterization and the exact phase count for any finite connected multigraph, including parallel edges. [Lean incidence theorem and fiber count](ProjectionLift.lean)

If $v$ is the number of vertices of $D$ and $e=\binom m2$, the number of admissible phase assignments is $2^{e-v+c}$. If there are $z$ projected cycles, choosing the endpoint at the start of each cycle contributes a further factor $2^z$. Each of the $m-A$ rows with spokes on different rings contains exactly one nonempty path. The others contain only cycles. Thus $v=z+m-A$, which gives the displayed formula. Selecting each color by its low endpoint at the first fixed vertex gives a unique representative of each exchanged pair. Reflecting its matching supplies the other color. Opposite phases on every repeated ring edge ensure that together they cover all four original edges exactly once.

For connected $D$, the earlier star parity already suffices. Summing the initial charges gives the sum of all row lengths, minus the path count, plus the sum of the spoke-label xors on the paths. The row lengths sum to $2e$. The first spoke label is zero, and a row with both spokes on one ring uses a high endpoint for its second spoke. If $B$ is the number of high second spokes, the adjusted sum is therefore $e-(m-A)+(B-A)=e-m+B$ modulo two. This vanishes by the [two-star parity identity](README.md#a-parity-condition-in-all-orders).

If two rows have the same odd cycle as an entire component, there is no lift. The two vertices of $D$ have an odd number of parallel edges between them and no other neighbors. Their initial charges agree, and each shared edge toggles one charge. A repeated even cycle can occur. The checker includes a K16 cover with a repeated four-cycle and exactly 524,288 lifts, and another cover with a repeated triangle and none. Direct matching enumeration gives both counts independently. Run `python3 cases/k15/two-fixed/lift_count.py --direct 190` to compare the formula with explicit enumeration over the 190 published example palettes and the corresponding changed stars. [Exact lift counter and examples](lift_count.py)
