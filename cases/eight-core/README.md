# Wild numbers of K23 and K29

Every minimum proper edge coloring of K23 has wild number **16**. At K29 the value is **20**. We give a counting proof with an exact certificate. The lower bounds are due to [Dawkins, Nappo, Tong and Zimbizi](https://arxiv.org/abs/2610.22142). We use the partition approach of [aadrianvv](https://github.com/1337isnot1337/solved-conjectures/issues/155) and the repository's earlier [two-region bound](../two-triple-cuts/one-failure/).

| Odd order | Free triples | Lower bound on the fraction with a connected coarse layout | Upper bound on the fraction with split cost at least one | Splittable layouts per million, at least |
| --- | ---: | ---: | ---: | ---: |
| 23 | 5 | 0.171000 | 0.145631 | 25,370 |
| 29 | 7 | 0.103969 | 0.095990 | 7,979 |

The last column uses exact fractions. The result also applies to the even successors by removing any vertex of an even coloring and then restoring its incident matching edges.

## Reserve eight vertices

Adjoin a root to complete the color classes to a one-factorization on $n+1=2k$ vertices. Relabel the $n$ ordinary vertices uniformly, keeping the root fixed. The slots consist of $t=(n-8)/3$ triples and eight singletons called the core. Draw two wild edges within each triple. Contract the triples. A coarse layout is good if adding a tree on all eight core vertices would connect every color.

For one color, temporarily leave all core points separate. Record the sizes $j$ of the intersections of its connected components with the core. If any $j=0$, assign this color cost zero. Otherwise, split the core by taking with equal probability a uniform three-subset or a uniform four-subset and its complement. Join each part by a tree. A color fails exactly if every component is confined to one part. Thus with $P(X)=\prod_j(1+X^j)$ its failure probability is

$$B=\frac{5[X^3]P+4[X^4]P}{560}.$$

Each four-subset and its complement are sampled with equal weight. On a good coarse layout, all colors have positive component intersection sizes. If $T=\sum B<1$, some split works by the union bound. Its trees use six further edges. The completed root has degree one in each color plus the wild edges, so deleting it preserves connectivity. The budget is $2t+6$.

## Probability of a good coarse layout

Use the [two-region calculation](../two-triple-cuts/one-failure/#counting-inside-and-outside-together) with a reserved block of size eight. Here we subtract the **entire** expected number of closed sides on layouts avoiding the forbidden root triples. Every disconnected color supplies at least one such side disjoint from the core. Its $j$ free triples have total size $3j$. Include the root on that side if $j$ is odd. A one-triple side has already been excluded.

Let $m$ be the number of distinct forbidden root triples. For each $2\le j\le t$ and each labeled closed side, count the forbidden triples inside and outside as $h,v$. If the side occurs, the partitions on the two regions are independent, with the core reserved outside. The existing avoidance recurrence bounds the probability of avoiding forbidden blocks on each region. A plane $a+xh+yv$ majorizes the product of these upper bounds. The checker takes the maximum required intercept at every feasible integer point for the supplied slopes, then sums the plane over labeled sides by the two-region incidence identities. A prescribed side occurs in
$$W_j W_{t-j}\binom{n-3j}{8}\quad\text{of}\quad W_t\binom n8$$
layouts, where $W_i=(3i)!/(6^i i!)$. Taking the worst lower bound over $m$ gives the third column. The calculation includes $j=t$.

## Variance of the split cost

Write $C$ for the number of matching edges within the core and $R$ for the number between root and core. Across all colors their sums are exactly 28 and 8. Set $F=B-(aC+bR)/560$, with $(a,b)=(7,8)$ at K23 and $(6,6)$ at K29. Centering the sum of $F$ gives precisely $T-\mathbb E T$.

Each individual matching is uniform under the relabeling, since permutations fixing the root still act transitively on perfect matchings. To compute $\mu=n\mathbb E B$ and $v=\operatorname{Var}(F)$, enumerate components by their numbers of triples, core vertices and roots. For $i$ triples and $s$ singletons there are $(3i+s-1)!!$ matchings when the number of points is even, and zero otherwise. Subtract all cases where the component of the first triple is proper, choosing its other triples and its singletons by binomial coefficients. With no triples, only a pair of singletons is connected. Use these connected counts to enumerate the component profiles recursively, always taking the component of a distinguished remaining block first. This counts each matching once. Components of types $(0,2,0)$ and $(0,1,1)$ give $C$ and $R$.

For two distinct colors the covariance of their scores is at most $\rho v$, with $\rho=13/132$ at K23 and $17/224$ at K29. The next section proves this bound. Thus $V=n(1+(n-1)\rho)v$ bounds the variance of $T$. Both means are below one. Applying the shifted-square inequality to $T-\mu$ with shift $V/(1-\mu)$ gives
$$\Pr(T\ge1)\le \frac{V}{V+(1-\mu)^2}.$$
Subtracting this upper bound from the coarse probability proves the result. It is immaterial what costs were assigned to colors with a component missing the core, provided the moments use the same convention.

## Covariance under a common relabeling

Consider all perfect matchings on $2k$ named points including the root. Two matchings form alternating cycles, with a shared edge counted as a cycle of length two. Their **type** lists the half-length of the root cycle first and the remaining half-lengths in sorted order. Two ordered pairs have the same type exactly when a root-preserving permutation carries one pair to the other. To see this, map the root to the root and traverse both cycles starting with the first matching, then pair and traverse the other cycles by length. Interchanging the two matchings preserves the type.

For each type $s$ let $A_s$ average a function of a matching over its type-$s$ neighbors. Each matrix is symmetric. They commute because every product is invariant under root-preserving permutations, hence constant on types and therefore symmetric. Transposing the product reverses its factors. For two colors of type $s$ the covariance is $\langle f,A_s f\rangle$ in the uniform inner product, where $f=F-\mathbb E F$. We need upper eigenvalue bounds on the complement of the constants for types with no part one.

Fix a reference matching $M$. It suffices to check functions constant on its type classes. Indeed any eigenvalue on the mean-zero space has a real eigenfunction nonzero somewhere. Relabel it to be nonzero at $M$, then average over the stabilizer of $M$. The result retains its value at $M$, has mean zero, and belongs to the same eigenspace. In this smaller space there are 195 coordinates at K23 and 508 at K29.

The certificate constructs a simultaneous eigenbasis in that space using three integer matrices. They sum over the following changes to a matching.

1. Re-pair two edges in either of the other two ways.
2. Make the same change with one chosen edge incident to the root.
3. Re-pair three edges without retaining any of them, using the eight alternating six-cycles.

All three are invariant symmetric matrices on the original space, hence commute with every $A_s$. On the type classes their entries count transitions from a representative. The class sizes are
$$W_s=\frac{(k-1)!\,2^{k-\ell(s)}}{\prod_j j^{m_j}m_j!},$$
where $\ell(s)$ counts all cycles and $m_j$ counts the nonroot cycles of half-length $j$. Order the reference edges with the root edge first and orient all but the root edge. Divide by each nonroot cycle's rotations, two directions and permutations among equal lengths. This also works at length one. The checker verifies detailed balance for all three matrices.

The supplied integer vectors are $W_s u_s$ coordinatewise. The checker verifies the three transposed matrix equations, equivalent by detailed balance to the original eigenvector equations for $u$. Each vector has value one at the reference matching. The three eigenvalues form distinct tuples, so the vectors are independent and span the space. Every $A_s$ preserves each of the resulting one-dimensional common eigenspaces. Its eigenvalue there is simply $u_s$, by evaluating at $M$. Drop the constant vector and maximize over all types without a shared edge. The two resulting rational maxima give the claimed $\rho$ by the spectral theorem.

## Replay and scope

From the repository root run the following with Python 3.10+ and a C++17 compiler.

    python3 cases/eight-core/check.py

The two compressed files contain candidate eigenvalue tuples and integer vectors. The replay checks every entry by exact integer arithmetic. The discovery procedure used approximate eigenvalues and modular spectral projections. The proof uses only the verified basis equations. The avoidance recurrence uses outward rounding and the replay enables undefined-behavior sanitization.

[Moments.lean](Moments.lean) proves the finite covariance sum, shifted-square count, and both exact numerical gaps. Run it with Lean and Mathlib v4.19.0. The graph reduction, orbit argument, and correspondence of the counting programs to their formulas are written proofs. The full graph theorem remains to be formalized in Lean.

[Spectral.lean](Spectral.lean) gives a second argument for the covariance bound over the rationals. Write $u_i$ for the normalized joint eigenvectors. Detailed balance and the distinct eigenvalue tuples give orthogonality with weights $W$. Set $c_i=1/\sum_t W_t u_i(t)^2$. Expanding the coordinate vector at $s$ divided by $W_s$ in this basis gives
$$\frac{[t=s]}{W_s}=\sum_i u_i(s)c_i u_i(t).$$
For each fixed matching $y$, invariance lifts the three radial equations to joint eigenvector equations for the columns $x\mapsto u_i(\operatorname{type}(x,y))$. The theorem `WildCore.Spectral.radial` takes these equations and the expansion above as hypotheses. It proves the bound for every centered function by orthogonality on the full matching space. The constant column contributes zero.

`WildCore.Spectral.fromSwitchCounts` derives the expansion from detailed balance, the eigenvector equations and the dimension count. It proves completeness by showing that the complementary projection has zero trace and nonnegative diagonal. [OrbitCount.lean](OrbitCount.lean) combines this theorem with the moment inequality. Its `countFromOrbits` derives the fraction bound using transport of individual matchings and pairs under relabeling, the class sizes, the switch counts and basis data, and the hypotheses on the costs and coarse layouts. `splitCost` gives the union bound for a failed layout. Instantiating these hypotheses for the graphs and verifying the certificate data inside Lean remain open.

To replay these three modules in the same directory with a Mathlib v4.19.0 environment on `LEAN_PATH`, run

    lean -o Moments.olean Moments.lean
    lean -o Spectral.olean Spectral.lean
    LEAN_PATH=".:$LEAN_PATH" lean OrbitCount.lean
