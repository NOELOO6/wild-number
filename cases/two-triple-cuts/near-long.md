# Controlling the remaining components at K39, K45 and K51

Every minimum proper coloring of K51 has a layout of **34 wild edges** in which every color is connected except possibly one. If a color fails, its two components each contain at least nine ordinary vertices. At K45 and K39 the analogous layouts leave at most two and four excess components, summed across all colors. These bounds also hold at K52, K46 and K40 by restoring the deleted vertex. Full connectivity at these orders remains open.

| Odd order | Wild edges | Fraction of layouts clearing all one- and two-triple cuts | Excess components on at least 1 in 1,000 layouts |
| --- | ---: | ---: | ---: |
| K39 | 26 | at least 4% | at most 4 |
| K45 | 30 | at least 5% | at most 2 |
| K51 | 34 | at least 7% | at most 1 |

In the last column the layouts also clear all one- and two-triple cuts. The fractions count partitions of all ordinary vertices into triples, with one tree drawn on each triple.

## Counting excess components

Adjoin the root to the odd-order coloring to complete each color to a perfect matching. Write $Z$ for the event that no chosen triple closes with the root and no two chosen triples form an ordinary closed six-set. For every colored connected component, record its number of ordinary triple blocks. Every component meets at least one triple. Deleting the root preserves the number of components because its only incident edge in a given color is its matching edge.

Put $t=n/3$ and, on $Z$, let $C$ count components using at most $\lfloor t/2\rfloor$ triples, summed over all colors. Every such component uses at least three triples. A color can have at most one component using more than $t/2$ blocks. Consequently $C$ dominates the sum over colors of their numbers of components minus one. For each positive integer $b$,

$$
\Pr(Z\text{ and }C<b)\ \ge\ \Pr(Z)-\frac{\mathbb E[C\,1_Z]}{b}.
$$

Indeed each layout in $Z$ with $C\ge b$ contributes at least $b$ to the unnormalized sum of the charges. Lean proves this finite counting inequality and the component comparison in its ordinary kernel. [Lean comparison theorems](NearLongComponents.lean)

The forest sieve gives the lower bound on $\Pr(Z)$ and the quadratic component certificates bound $\mathbb E[C\,1_Z]$. The proof applies the same rooted cycle census, disjoint-edge recurrence and connected-component profiles as for K57. Here $b$ is 5, 3 or 2, respectively. For $n\equiv3\pmod6$, two colors share at most $(n-9)/6$ ordinary six-sets, with one extra allowed when the root lies on a four-cycle. Every shared six-set must itself be one alternating six-cycle. The rooted-square count and the other bounds in the sieve therefore apply at each of the three orders. The exact replay uses 18 long-component price systems per order and unconditional regional intervals after vertex deletion. [Forest and component proof](forest-sieve.md) · [Integer and rational checker](forest/verify.py)

Restoring a deleted vertex of an even-order coloring attaches it by its matching edge to an old vertex in every color. This preserves the component count and the lower bound on the sizes of the old components. At K51 a failed color must have exactly two components, and on $Z$ both contain at least three ordinary triples.

## Replay

From the repository root, run the command for each order. It rebuilds the rooted avoidance tables, verifies the rational component prices and covers all feasible short-cut counts with outward-rounded integer inequalities.

```sh
python3 cases/two-triple-cuts/forest/verify.py 39
python3 cases/two-triple-cuts/forest/verify.py 45
python3 cases/two-triple-cuts/forest/verify.py 51
```

At K51 the sole failed color, if present, has at least 248 ordinary vertex exchanges that restore its connectivity. Exact counts in the other colors give a sufficient condition for one of these exchanges to repair the full coloring. [Swap criterion and proof](swap-repair.md) A count by bridge number improves the guarantee on a selected layout to 338 ordinary exchanges, or 372 including the singleton at K52. [Bridge distribution and proof](repair-distribution.md)
