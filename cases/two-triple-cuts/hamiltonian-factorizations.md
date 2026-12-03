# Every deletion of a perfect one-factorization of K52

If the union of every two colors in a one-factorization of K52 is a Hamiltonian cycle, **every specified deletion admits a connected 17-triple layout**. Thus each such coloring of K51 attains 34, and its completion attains 34 at K52. Fix the root throughout. The proof uses the shared-pair moment threshold in the [nine-point blocker catalog](blocker-catalog.md) and the [coupled hub sieve](hub-selection.md).

Let $P_9$ be the proportion of connected nine-point frames. In such a frame, a hub triple is bad when separating it from the remaining six breaks some color. Write $d_e$ for the number of bad triples containing a hub pair $e$, and $M_2=\sum_e\binom{d_e}{2}$. A bad subdivision must contain a bad triple, since every color component in a connected frame meets at least one of the three new blocks. If all subdivisions fail, the bad triples form a blocker. The catalog and convexity give $M_2\ge150$ for every blocker. It suffices to prove $\mathbb E[1_{\rm connected}M_2]<150P_9$.

There are no four-cycles, so all 1,275 color-labeled rooted triples are distinct. There are no ordinary six-cycles, so no two matchings are closed on the same six ordinary points. In the forest parameters this gives $m=1275$ and $D=0$. The feasible range from the forest incidence bounds is $58650\le X\le117300$. Splitting it into 17 integer intervals removes any assumption that $X$ takes a particular value.

## Two witnesses in different colors

Fix distinct colors $c,d$. Count ordered triples $R_c,R_d$ of hub points with $|R_c\cap R_d|=2$, with each triple witnessed by its specified matching. For a connected frame, the $R_c$ side is a unique closed support of $c$: it contains $R_c$ and every opened component meeting $R_c$. The analogous support belongs to $d$. Count all $c$-closed supports while enforcing connectivity on both $d$ shores. Interchanging the roles gives a second upper bound. Taking the minimum within each joint signature preserves the bound.

If the two supports have ordinary sizes $a,b$ and intersection size $i$, the four intersections have sizes $i,b-i,a-i,51-a-b+i$. Their required hub socket counts are $2,1,1,5$. The remaining points in each cell split into ordinary triples. The existing alternating-cycle transfer counts $c$'s closed supports by a binary word on the 26 cyclic matching edges. This determines how many $d$ edges have zero, one or two endpoints on that support, and distinguishes the root edge and the edge through $c(\mathrm{root})$. Choosing $d$'s support then gives the four cell sizes, the cross-edge count of $d$ on both its shores, and both root-mate membership bits. These bits, $a,b$ and $i$ are retained when reversing the two colors.

For cell sizes $s,t$, the number of labeled matchings with exactly $k$ edges between the cells is
$$
\binom{s}{k}\binom{t}{k}k!\,(s-k-1)!!(t-k-1)!!.
$$
An odd unmatched remainder contributes zero. When the edge of the singleton root is prescribed to use one of the cells, first choose its mate from that cell and remove that point. To count matchings attached to the joined hub, subtract cases where the hub component contains only a proper selection of the prescribed ordinary blocks or omits the root. The internal and external polynomial coefficients convolve by the cross-edge count. By permutation symmetry, dividing these attached matching counts by the corresponding unrestricted counts gives the fraction of the compatible partitions which attach to the hub.

Also bound each shore by the product of the two regional probabilities that its ordinary triples avoid rooted and two-block obstructions. These cells are partitioned independently before imposing connectivity. Each cell uses the smaller of a direct bound with its assigned hub sockets reserved and a bound conditional on those chosen sockets. A fourth-order regional forest enclosure adds the connected tree and wedge corrections, including the possible sign of the degree-one residual of a four-vertex tree. All supplemental linear planes are checked against every matching signature. The final different-color charge is multiplied by $\binom{51}{2}$. Equivalently, sum over ordered distinct colors and divide by two to account for the ordering of the two triples. The alternating-cycle type is $(26)$ for every pair.

## One color and the available frame mass

If one color witnesses both triples, its opened socket components respect all four membership cells. The same-color recurrence in [the pair-moment checker](same_color_pairs.py) counts freely how the fourteen exterior blocks and the root are distributed over four shores attached to hubs of sizes $2,1,1,5$. On each shore cap its attached matching count by the short-avoidance bound times the total matching count. There are 51 colors and $36\binom72=756$ choices of a socket pair and two unordered tips.

For a lower bound on $P_9$, reserve three fine triples in the forest component charts. The short-free mass less the expected number of long exterior components bounds the connected mass from below. For $3\le j\le8$ select the connected $j$-shore and put all three marks outside it. For $9\le j\le14$ select its $17-j$ complement and put all marks inside. The complementary component must be connected in that orientation. Each prescription uses $\binom{k}{3}/\binom{17}{3}$ when $k$ unprescribed triples on the required shore remain.

The interval calculation certifies a strict surplus of at least $0.0136340$ in $150P_9$ over the two charges throughout the feasible range. This produces a connected frame with $M_2<150$, so a full subdivision connects every color.

The shared-pair bounds and regional certificate were developed by the collaborating joint_wild agent. Wolfe constructed a member of this class. Its 52 deletion witnesses also have a direct, separate end-to-end Lean proof. [Wolfe’s construction and the checked drawings](wolfe52.md)

## Replay

Run `python3 cases/two-triple-cuts/forest/verify_hamiltonian.py` with a C++20 compiler. The checker uses rational matching counts, integer probability enclosures and the standard Python library. It regenerates the numbers used in the Lean table and compares every row. For an independent check of the two-color transfer run `python3 cases/two-triple-cuts/check_socket_pair_moment.py`. It enumerates every nine-frame directly for every rooted alternating-cycle type at K9 and K15 and compares the complete results by both shore sizes, intersection and both root mates.

The Lean module checks the interval arithmetic and the final finite-set implication. The exact matching recurrences, forest estimates and blocker classification supply the numerical premises through the cited checkers.
