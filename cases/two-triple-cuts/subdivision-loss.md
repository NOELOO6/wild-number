# Forty-two wild edges on K63 and K64

Every minimum proper coloring of K63 or K64 has wild number **42**. For every coloring of K63, at least **1,500 per million** partitions of its vertices into 21 triples connect every color. Drawing two wild edges per triple gives the upper bound. Restricting an even coloring to 63 vertices and restoring the omitted vertex gives the result on K64. The universal lower bound gives equality. [Lower bound and transfer](../../verification/exact/UniversalLower.lean)

Complete the odd coloring with a root. Use the K69 notation for the family of rooted forbidden triples, the distinct ordinary six-sets $J$, the avoidance event $Z$, and the charges for longer connected components. Write $E=|J|$, $L$ for the six-set label count, $D=L-E$ and $H_*$ for the number of rooted forbidden triples inside labeled six-sets, counted with those six-set labels. The K63 argument keeps a single quantity for the loss inside six-sets across its first three moments. It also averages over the exterior of a longer component before charging that component. [K75 counting identities](README.md) · [K69 refinements](remaining-regions.md)

## Pair incidences of rooted triples

In a $q$-point region with $a$ distinct forbidden triples, let $d_i$ and $g_{ij}$ be their vertex and pair degrees. Set $g_{ii}=0$. The row sums of $g$ equal $2d_i$ and all entries sum to $6a$. With $G=\sum_{i<j}g_{ij}^2$, for $q>2$ one has

$$4(q-1)\left(\sum_i d_i^2-G\right)\le18a^2+(q-1)(q-6)G.$$

Lean proves this for arbitrary rational pair weights with the indicated row sums. For a symmetric matrix, expand the sum over $i\ne j$ of $(t g_{ij}-x_i-x_j)^2$. Write $r_i$ for its row sums and $s=\sum_i r_i$. Taking $x_i=2(q-1)r_i-s$ and $t=2(q-1)(q-2)$ gives the inequality after cancellation. [Ordinary-kernel proof](../absorption/PairIncidence.lean)

For one root every pair has at most three labels, so at least $b_{\min}$ pairs are present when the region has at least $b_{\min}$ triple labels. For $g\in\{1,2,3\}$, $g^2\le4g-3$. Thus $G\le12a-3b_{\min}$. At $q\ge6$ these bounds tighten the lower estimate for the number $a(a-1)-\sum d_i^2+G$ of ordered disjoint forbidden triples. The same upper bound on $G$ also tightens its upper estimate. For vertex and pair degree bounds, the local excess of label multiplicity above one is at most $b_{\max}-a$ and the local deficit below three is at most $3a-b_{\min}$. The avoidance recurrence uses the resulting degree intervals at every removal. [Directed integer recurrence](../absorption/avoidance.cpp) · [Bonferroni recurrence and region notation](../absorption/conditioned.md)

## A common loss for all subdivisions

For a distinct marked six-set $S$, let $f_S$ be the fraction of its ten subdivisions containing a forbidden triple. Put $F=\sum_{S\in J} f_S$. A forbidden triple lies in exactly one subdivision of $S$, and a subdivision contains at most two forbidden triples. The six-set incidence bound gives

$$\max(H_*/5,H_*-9D)/20\le F\le\min(E,H_*/10).$$

Write $p_1,p_2,p_3$ for the probabilities that one, two or three specified disjoint six-sets are realized. Let $l_q$ be the minimum lower avoidance bound available at size $q$. The first-moment charge before the interior test decreases by at least $p_1 l_{n-6}F$. For ordered disjoint pairs, let $P_-$ be the lower pair count and $s_+$ an upper bound on the number of neighbors of one six-set. The two independent subdivisions spoil at most $2s_+F$ pairs in expectation. The lower bound for the pair moment therefore uses this loss both with the uniform exterior bound and with the affine mean bound of the K69 proof.

For ordered triples of mutually disjoint six-sets write $s_-$ for a lower bound on the distinct choices after the first, and $r_-,r_+$ for bounds after two. With $F\le F_+$ the probability loss from forbidden subdivisions, summed over ordered triples, is at least

$$F\max\{s_-r_-,\ 3s_-r_--3F_+r_+\}.$$

The first term uses the first six-set alone. The second uses inclusion-exclusion through pairs for the three independent subdivisions. Each of the three pair-intersection sums is at most $F^2r_+$. Multiplication by $p_3 l_{n-18}$ gives a subtraction from the upper third moment. The K69 shared-triple bound still applies. Together these estimates give a lower bound on the disjoint-pair credit for each possible $F$.

## Averaging over a longer component

For a component with $j\ge3$ triples put $a=j\bmod 2$, $b=(3j-a)/2$, $k=(n-1)/2$ and $q=n-3j$. Its support uses $b$ of the chosen color's ordinary matching edges and includes its root partner if $a=1$. The inside connectivity fraction depends only on $j$ and $a$. Thus conditioning on connectivity preserves the uniform choice of color and matching edges. Let $Q$ denote the $q$ ordinary points outside.

Fix $U$ of size $v\in\{6,9,12\}$. For a color write $i$ for its internal edges in $U$, and $e$ for the indicator that its root partner belongs to $U$. If $ae=1$ then $U$ cannot lie in $Q$. Otherwise its probability of doing so equals $p(v-i-e)$, where $p(h)=\binom{k-h}{b}/\binom{k}{b}$. The function $d\mapsto p(v-d)$ has nonnegative second differences. Its tangent at zero and its endpoint chord bound it below and above. Take $d_{\max}=\lfloor v/2\rfloor$ for $a=1$, and $\lceil v/2\rceil$ for $a=0$.

Summing $i$ over colors gives $\binom v2$ and summing $e$ gives $v$. The upper bound on the sum of eligible savings $i+e$ is $C=\binom v2+(1-a)v$. Its lower bound is $C-av\lfloor(v-1)/2\rfloor$. At $v=6$, averaged over $U\in J$, another lower bound is $C-a\min(12,3H_*/E)$. In a color with its root partner in $U$, each internal edge gives a label of a forbidden triple inside $U$. Each such triple has at most three labels. These estimates give lower and upper inclusion bounds $b_v,u_v$ by averaging the tangent and chord. Only $b_6$ needs the improvement averaged over $J$. All uses of $u_v$ are pointwise.

Let $X_Q$ count marked six-sets realized on the exterior and $Z_Q$ mean that it avoids the forbidden triples. There are on average at least $e_-=\max(\lceil J_-(q)/5\rceil,J_-(q)-D,E b_6)$ distinct marks in $Q$. Their bad-subdivision mass is at most $F u_6$ on average and also at most one tenth of the K69 local incidence bound. For the mean exterior forbidden count after a mark, let $N$ be the count of disjoint pairs of a forbidden triple and a labeled six-set in the full region. There are at most $N-Dv_{\min}(n-6)$ such pairs for distinct six-sets. Each union occupies nine points and survives with probability at most $u_9$. Divide this upper sum by $e_-$ and apply the lower affine avoidance bound at size $q-6$. This gives the improved first moment of $X_Q1_{Z_Q}$ after multiplying by the local six-set realization probability and subtracting the bad-subdivision contribution. The uniform lower avoidance bound gives a second valid estimate.

For the exterior second falling factorial moment, each ordered disjoint pair of six-sets contributes only when its twelve points survive. Each ordered pair sharing a triple requires nine surviving points. Multiply the full-region upper counts for these two types by $u_{12},u_9$, their exterior realization probabilities, and the upper avoidance bounds on the leftover points. The earlier pointwise K69 second moment is another upper bound. Applying the integer positive-count inequality to these first two moments bounds $\Pr(X_Q>0,Z_Q)$ from below. Every such outcome was already excluded by an ordinary two-triple cut, so its component mass is credited against the longer-cut charge. [Exact formulas for both moments](subdivision_loss.py)

## Verification

The checker visits each feasible integer count of distinct rooted triples. It bisects the interval of possible distinct six-set counts and bounds all admissible $F$ in each interval. The first, second and exterior moment estimates use affine bounds in $F$. At a trial point the checker selects admissible lines and integer moment inequalities, then checks their sum at the endpoint minimizing that whole line. If needed it subdivides the interval. A trial point alone cannot certify an interval. All arithmetic after the outward-rounded recurrence uses rational numbers.

From the repository root run

```sh
python3 cases/two-triple-cuts/six_sets.py 63 --per-million 1500
```

The calculation certifies 8,262 six-set intervals. The matching counts and their combination into the K63 conclusion are the written argument and exact checker. Lean's ordinary kernel verifies the pair-incidence inequality and the disjoint-pair overlap inequality used here. [Checker](six_sets.py) · [Lean overlap bound](DisjointSixCredit.lean)
