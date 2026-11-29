# A prescribed set of four to six terminals

Let $N\ge16$ be even, and fix any minimum proper coloring of $K_N$. Choose a set $U$ of the size in the table. At least **one in 100** partitions of its complement into triples has the following property. After drawing a tree in each triple, **every component of every color meets $U$**. The same exterior works simultaneously for all choices of a singleton in $U$.

| $N$ modulo six | Size of $U$ | Which prescribed sets work |
| --- | ---: | --- |
| 4 | 4 | Every four-set whose six edges have distinct colors |
| 2 | 5 | Every five-set |
| 0 | 6 | Every six-set containing at most two edges of any one color |

The restrictions are necessary. If a matching closes the entire terminal set, all exterior vertices of that color lie in components disjoint from it. Every specified vertex belongs to a qualifying set. For even $s=4,6$ the number of closed $s$-sets through one point is at most $(N-1)\binom{(N-2)/2}{s/2-1}$, less than $\binom{N-1}{s-1}$ at the orders in the table.

For the odd graph $K_{N-1}$, complete its matchings by adding its root $z$ and prescribe $U$ through $z$. Draw a tree on the other $s-1$ terminals. This produces $2(N-s)/3+s-2=\lfloor2N/3\rfloor$ wild edges, the conjectured number. A color succeeds **exactly when its old component at $z$ also meets another terminal**. If it fails, it has two components, one containing every ordinary terminal and the other containing the partner of $z$. Removing the leaf $z$ preserves this conclusion. For $K_N$ the singleton can be chosen after the exterior is fixed. Full connectivity still requires a common successful singleton or a suitable choice of exterior for the prescribed root. [Lean path criterion](TerminalContact.lean)

At $K_{15}$ every triple $A$ for which $A\cup\{z\}$ is rainbow can be prescribed. At least $29/77$ of its 15,400 exterior partitions have the stated property. This is a choice of **5,800 exteriors through each clean triple**. Every ordinary six-point failed side then contains $A$, and every failed color has just two components.

## Counting exterior components

Write $s=|U|$, $q=N-s=3t$ and $W_t=(3t)!/(6^t t!)$. A matching with $b$ internal terminal edges has $k_b=(N-2s)/2+b$ free pairs. The multiplicities for $b=0,1,2$ are $N-1-\binom{s}{2}+d$, $\binom{s}{2}-2d$, and $d$, where $d$ counts the colors with two internal edges. In the four-terminal case $d=0$.

A component missing the terminals must consist of an even number $j$ of exterior triples. Its support is a union of $3j/2$ free pairs. The expected number of closed $j$-block supports in one color is
$$
R_b(j)=\binom{k_b}{3j/2}\frac{W_jW_{t-j}}{W_t}.
$$
For connected supports multiply by the fraction of perfect matchings on $j$ triples that connect them. Conditional on the support, its subdivision is uniform. The matching recurrence subtracts the smaller possible components of the first triple. [Connected matching recurrence](../one-extra/piece-moments/check.py)

## Two-block supports

Write $p_h(Q)=W_{Q/3-h}/W_{Q/3}$ for the probability that $h$ specified disjoint triples occur on $Q$ free vertices, taking zero when they do not fit. Ordinary closed six-sets have $L=\sum_c\binom{k_c}{3}$ labels and $L-D$ distinct supports. Every such support has ten subdivisions. The mean number $X$ of distinct realized six-sets is $10p_2(q)(L-D)$.

For a region of $Q$ points the internal matching edge counts $k_c$ sum to $\binom Q2$ and lie between $\max(0,Q-N/2)$ and $\lfloor Q/2\rfloor$. Let $M(Q)$ and $M'(Q)$ bound $\sum_c\binom{k_c}{3}$ from below and above. Convexity gives the lower by balancing the edge counts, and the upper by moving to the ends of the interval. The number of ordered disjoint pairs of distinct six-sets is at least
$$
\max\{0,LM(q-6)-D\min(L+M(q-6),2M'(q-6))\}.
$$
Indeed each first label has at least $M(q-6)$ disjoint labels. Deleting the excess labels removes at most $2DM'(q-6)$ ordered pairs. Alternatively each of the $L-D$ remaining first sets has at least $M(q-6)-D$ choices. Multiply by $100p_4(q)$ to get a lower bound $A$ on their ordered realized incidences.

For a realized set $i$ let $h_i$ count the disjoint realized sets. On each layout $\sum_i h_i/(1+h_i)\le (X-1)_+$. Given two ordered disjoint realized sets $i,j$ and their subdivisions, the mean number of further neighbors of $i$ is at most
$$
V(R)=10p_2(R)M'(R)+2p_1(R)\min\{\tbinom R3,R+3\lfloor(R-1)/2\rfloor\},\qquad R=q-12.
$$
Take $V(R)=0$ for $R<3$. An additional neighbor can lie entirely outside, or share one of the two blocks of $j$. At a fixed shared triple a color with three matching edges across forces its new triple. One specified point has at most $R$ possible partners. With a matching edge inside the shared triple there are at most three possible colors. Each forces one exterior point and requires an additional free pair. These give the second term. Over ordered incidences, the mean of $1+h_i$ is at most $2+V(R)$. Convexity of its reciprocal gives $\mathbb E[(X-1)_+]\ge A/(2+V(R))$. Subtract this credit from the mean count before adding the connected supports of four or more blocks.

## A large component whose complement is one triple

At orders 26, 32 and 38 some five-sets need an additional estimate. A closed side of $t-1$ triples leaves a particular free triple $T$. Conditional on $T$, if another six-set is realized within the $Q=q-3$ remaining points, the layout has already been charged. Replace the connected charge for $t-1$ by the unrestricted support charge times an upper bound for seeing no such six-set.

At order 38, the mean number of distinct realized six-sets in the remainder is at least $10p_2(Q)(M(Q)-D)$. Conditional on a realized set and its subdivision, the mean number of others is at most $V(Q-6)$. Size-biasing by the number of realized sets gives a lower bound on the probability of a hit by dividing the mean lower bound by $1+V(Q-6)$.

At orders 26 and 32 use the first two binomial moments instead. Enumerate the histogram of internal edge counts in the $Q$-point region. The color planting $T$ matches the whole remainder, so one count is $Q/2$. Each of the $d$ doubles retains at least $(N-10)/2-1$ pairs. Only colors having an internal terminal edge can attain $Q/2$, giving at most $10-d$ such colors.

For two different matchings with $a,b$ internal edges let $I$ count points covered by both in this region. If their ordinary six-sets are disjoint their joint realization probability is $100p_4(Q)$. If their intersection has three points it is $p_3(Q)$, since that intersection and the two differences must all be blocks. Distinct six-sets have no other compatible intersection. The union of the partial matchings is a disjoint union of alternating paths, even cycles of length at least four and isolated vertices. The checker enumerates the multisets of these components. On each path or cycle it marks up to three edges per color, counting common endpoints by adjacent selected edges, including the wraparound on cycles. This supplies an upper bound for the weighted incidence at each $(a,b,I)$. For the same color only disjoint choices of three pairs each are possible.

For a fixed first color, $\sum_{c'\ne c}I_{c,c'}=2a(Q-2)$, since each covered point has exactly $Q-2$ other internal colors. Subtract an endpoint price times $I$ from each pair upper bound, maximize the residual, and add back this known sum. The integer prices in the checker include one term for each of the two colors. This bounds the second falling moment using all labels on distinct supports. The first moment uses at least $\sum_c\binom{k_c}{3}-D$ distinct supports. Their difference with half the second falling moment bounds the hit probability from below. The checker minimizes over the histograms and every feasible duplication count $D$ using rational breakpoints. [Partial matching census](partial_pairs.cpp) · [Exact arithmetic](check.py)

## Uniform tail

For $68\le N$ and $t<300$, the unrestricted first moment suffices. Each support count is convex in $b$, so the checker uses the largest permitted $d$. For $t\ge300$ the following estimates give a uniform bound. Let $\eta=s-2b$ be the number of terminal partners outside. For even $j$, bound $R_b(j)$ by the reference term
$$
P(j)=\binom tj\frac{(3j-1)!!}{(3t-1)(3t-3)\cdots(3t-3j+1)}.
$$
For even $t$ this is the case $\eta=0$. For odd $t$ the case $\eta=1$ has denominators larger by one, and increasing $\eta$ further removes free pairs. Write $f(j)=9j+5/(j+2)$. The reference terms satisfy $P(j+2)/P(j)=f(j)/f(t-j-2)$. They decrease up to the middle. Since $f(j)\le9(j+1)$ and $f(t-j-2)\ge9(t-j-2)$, we get $P(4)\le4P(2)/t$ and $P(6)\le24P(2)/t^2$. There are at most $t/4$ even indices from six through the middle. Also $P(2)=5t/[2(3t-1)(3t-5)]$ gives $(N-1)P(2)<0.86$ for $t\ge300$.

For even $t$ the reference terms are symmetric. On the far side $h=t-j<t/2$ at least two endpoints are reserved, which costs a factor at most $h/t$ by taking one fewer available pair in the support count. The contribution at $h=2$ is at most $2P(2)/t$, and the other terms are bounded by the same estimates starting at four. The total mean is less than $0.86(1+22/t)$.

For odd $t$ let $G(h)$ be the far-side term with $\eta=1$, so $h$ is odd. Direct division gives $G(1)=1/(3t-2)$ and
$$
\frac{G(h+2)}{G(h)}
=\frac{9(h+1)-1/(h+1)}{f(t-h-2)}
\le\frac{h+1}{t-h-2}.
$$
The terms decrease through the half range, $G(3)\le3G(1)/t$ and $G(5)\le15G(1)/t^2$. At $h=1$ at most five colors have $\eta=1$. All others pay at least one additional factor $(3h-1)/(3t-1)\le h/t$. The $h=1$ contribution is at most $9/(2t)$. Summing from three onward costs at most $7(N-1)G(1)/t\le14/t$. With the near half the mean is less than $0.86(1+10/t)+37/(2t)$. Both parity bounds are below $0.99$.

Run `python3 cases/prescribed-core/check.py` from the repository root. The counting and the infinite tail are written proofs with an exact arithmetic replay. Lean's ordinary kernel checks the graph criterion for the remaining singleton.
