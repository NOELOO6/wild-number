# A rainbow five-set through every prescribed vertex

In any proper edge coloring of K16 with fifteen colors, **every vertex lies in a five-set whose ten edges have distinct colors**. Moreover, that five-set extends to six points using at least thirteen of the fifteen colors. As a result, after the [rainbow six-set case](README.md), it suffices to study K16 colorings containing a six-set with exactly one or two doubled colors and no tripled color.

Fix a vertex $v$. For a five-set through $v$, let $D$ count the colors that occur twice inside it. Each color is a matching, so none can occur three times and $0\le D\le5$. Let $n_i$ count the five-sets with $D=i$.

- There are 1,365 five-sets through $v$.
- Fix one color. Of the 28 pairs of its edges, seven have $v$ as an endpoint and each of those extends to twelve five-sets through $v$. Each of the other 21 pairs extends to precisely one such set, by adding $v$. The total over fifteen colors is $\sum i n_i=15(7\cdot12+21)=1,575$.
- Fix two colors. Their union consists of disjoint even alternating cycles. If $v$ lies in a four-cycle, add any of the twelve other points to that cycle. Otherwise the five consecutive vertices of the cycle in each of the five positions containing $v$ are distinct five-sets. In both cases each of the two colors occurs twice. Consequently $\sum \binom{i}{2}n_i\ge5\binom{15}{2}=525$.

If $n_0=0$, the first two counts give $n_2+2n_3+3n_4+4n_5=210$. Multiply by five and subtract twice the count of pairs of repeated colors. The result is $3n_2+4n_3+3n_4\le0$. But then $4n_5=210$, an impossibility.

On any rainbow five-set each of the ten internal colors uses three edges from base vertices to outside vertices. Consequently the eleven possible extensions have exactly thirty repeated-color incidences between them. Some extension repeats at most two colors. The five new edges have distinct colors, so the resulting six-set has no color occurring three times. If there is no extension with zero or one repeat, **at least three** have exactly two.

## The count for larger even orders

For even $n\ge16$, the same argument gives at least
$$\frac{(n-1)(n-2)(n-6)(n-16)}{24}$$
rainbow five-sets through any vertex of a minimum proper coloring of Kₙ. Indeed $1_{D=0}\ge 1-D+\tfrac25\binom D2$ holds for $0\le D\le5$. The sum of $D$ through the vertex is $5(n-1)(n-2)(n-4)/8$ by the same count of pairs of disjoint edges in one matching. The pair lower bound is $5\binom{n-1}{2}$. The integrality argument above handles the zero lower bound at $n=16$.

[Lean replay](RainbowFive.lean) checks the finite incidence counts on sixteen vertices, including all seven possible lists of alternating cycle lengths, and proves the integer implication. The cycle decomposition, counting interpretations and larger-order formula are written arguments.
