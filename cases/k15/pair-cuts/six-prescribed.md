# Six prescribed colors on K15

Choose any six colors of a minimum proper coloring of K15. At least **six distinct partitions into five triples** clear every ordinary two-triple cut in every color and connect all six chosen colors with ten wild edges. Each of these partitions has two starting triples containing at least four of the six chosen root mates. A coloring of K16 gives the same result after any prescribed deletion. [Two-color completion theorem](two-prescribed.md#two-prescribed-colors-on-the-same-seven-points) · [Lean census and arithmetic](SixColors15.lean)

Complete the coloring at the root $z$ and write $M$ for its six mates in the chosen colors. Look for a seven-point frame containing $z$, with at most two matching edges of any color. If the frame contains $l$ points of $M$ then the other $6-l$ have to come from the nine points outside $M$. The numbers of candidate frames for $l=4,5,6$ are 540, 54 and 1.

With six mates inside an admissible frame, each named matching rules out at most one split by closing a starting triple with the root. This leaves at least four of the ten splits. With five mates inside, at least six splits can protect the exterior mate's color, leaving at least one after the five interior tests. With four inside, require at least one of the two exterior named colors to have at most one edge in the seven. At least six splits then satisfy the two-color completion test. At most four splits fail the interior tests, leaving at least two. In all three cases an interior mate prevents an exterior triple from closing with the root in its color. [Split and completion checks](TwoColors15.lean)

## Counting frames

For each matching record the number $d$ of its edges lying completely in $M$. Its root partner determines whether the matching is named. Permutations within $M$ and its complement put every matching with the same data in a single class. The following counts give the number of candidate frames where that matching has three internal edges. The single-matching check constructs a representative and tests each possible frame. [Lean check](SixColors15.lean)

| Root mate | $d$ | Four mates inside | Five mates inside | Six mates inside |
| --- | ---: | ---: | ---: | ---: |
| Outside $M$ | 0 | 0 | 0 | 0 |
| Outside $M$ | 1 | 18 | 0 | 0 |
| Outside $M$ | 2 | 25 | 4 | 0 |
| Outside $M$ | 3 | 36 | 6 | 1 |
| Inside $M$ | 0 | 30 | 0 | 0 |
| Inside $M$ | 1 | 45 | 6 | 0 |
| Inside $M$ | 2 | 44 | 14 | 1 |

For a four-mate frame, the omitted pair $u,v$ of named mates determines the four points $M'=M\setminus\{u,v\}$. The other two points of the frame form a pair from the exterior nine. Let $B_{uv}$ count the choices of that exterior pair for which both omitted colors have exactly two matching edges inside the frame. For a named color at $u$ write $d_u$ for its count inside $M$. Let $e_{uv}$ be 1 if $v$ lies on one of those edges and 0 otherwise. Put $p_0=0,p_1=11,p_2=24$. The pair census proves

$$2B_{uv}+p_{d_u}e_{uv}+p_{d_v}e_{vu}\ \le\ T_{d_u,d_v},
\qquad T=\begin{pmatrix}12&17&32\\17&28&41\\32&41&64\end{pmatrix}.$$

To verify the inequality, lay out the alternating cycles of the two perfect matchings, with the root first on its cycle. The cycle lengths are even and at least four. Dividing the lengths by two gives all partitions of eight into parts of size at least two, with the root part distinguished. The checker generates the eleven resulting types, chooses four points in addition to the two prescribed root mates, and tests all 36 exterior pairs. In particular, both resulting matching edge counts are evaluated on the same exterior pair. [Pair census](SixColors15.lean)

For each $u$, the five flags $e_{uv}$ sum to $2d_u$. Consequently the total number of four-mate frames to charge for this extra restriction is at most

$$\left\lfloor\frac{\sum_{u<v}T_{d_u,d_v}-\sum_u2d_u p_{d_u}}{2}\right\rfloor.$$

The six named degrees lie in $\{0,1,2\}$. The nine other degrees lie in $\{0,1,2,3\}$. Their sum is 15 because each edge of $M$ belongs to exactly one color. There are 304 possible pairs of degree histograms. For each histogram subtract the relevant single-color charges from 540, 54 and 1, and subtract the pair charge from the four-mate count. Replace a negative lower bound by zero. Write the resulting bounds as $f_4,f_5,f_6$. In every row there are at least six qualifying frames. Writing $h=f_5+4f_6$, each row also gives either $h\ge6$ or $2f_4+2h>15$. [Histogram certificate](SixColors15.lean)

## Counting distinct layouts

A partition has at most one pair of triples containing five or six mates. If it has such a pair, it has at most one other pair containing four. Otherwise at most three pairs contain four. These statements follow by distributing the six mates among five triples of size three. [Multiplicity check](SixColors15.lean)

The five-mate and six-mate frames give at least $h$ layout incidences and occur in distinct layouts. The four-mate frames give at least $2f_4$ additional incidences. If $N$ layouts are present, counting one unit per four-mate incidence and two per incidence with five or six mates gives $2f_4+2h\le 3N$. The two histogram alternatives therefore both give $N\ge6$.
