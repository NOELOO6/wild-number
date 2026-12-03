# Thirty-four wild edges after redrawing ten Steiner colors

Every minimum proper coloring of K51 with at most **675 distinct rooted triples** has wild number **34**. At least one partition per million into seventeen triples connects every color when a tree is drawn on each triple. This covers every Steiner triple-system coloring and every proper recoloring of up to ten of its color classes. At K52 it suffices for any one vertex deletion to meet the same condition.

## Which triples to count

Each of the 51 colors misses one vertex and has 25 edges. For a color missing vertex $r$, record the triple $\{r,u,v\}$ for each edge $uv$ of that color. Write $m$ for the number of distinct triples after removing duplicates. There are 1,275 labels. A triple receives at most three labels, so $425\le m\le1275$.

In a Steiner triple system every pair belongs to exactly one block. Color the edge $uv$ by the third point of its block. Each point misses precisely its own color. Each block gives the same rooted triple in its three colors, so $m=425$. If $r$ color classes are redrawn, each unchanged class contributes only old triples and each changed class contributes at most 25. This argument allows the missing vertices of the changed classes to permute. Thus $m\le425+25r$, and ten changed classes give $m\le675$. The same argument bounds the effect of any specified number of changed ordinary edges when the missing vertex of each color stays fixed. [Lean union and redraw lemmas](NearLongComponents.lean)

## Why all colors connect

Use the forest sieve for K51. Let $Z$ be avoidance of all cuts on one or two ordinary triples. On $Z$, let $C$ count, over all colors, the connected components with at most eight of the seventeen triple blocks. If a color disconnects, at most one of its components can use more than eight blocks, so $C\ge1$. Consequently the winning fraction is at least $\Pr(Z)-\mathbb E[C\,1_Z]$. [Component comparison and forest argument](near-long.md)

The checker bounds this difference directly. It uses eighteen rational long-component price systems, 96 subdivisions for the exterior counts, and integer interval arithmetic. Separating six-set edges whose closing matchings are transversal from those carrying an internal matching edge sharpens the triangle and four-vertex forest terms. The 27 consecutive parameter bands cover every integer from 425 through 675. Across the full range the cumulative lower bound is 1,004,303 in units of one trillionth. [Forest edge counts and proof](forest-edge-types.md)

Since the final bound exceeds one per million, a winning partition exists. Seventeen two-edge trees use 34 edges. The universal lower bound gives equality. At K52 restore the deleted vertex using its incident matching edge in each color. [Universal lower bound and even transfer](../../verification/exact/UniversalLower.lean)

The hosted replay regenerated the avoidance tables and rational prices from source and tested 200,014 root boxes or subproblems in total. The finite-set bounds and component-counting inequalities are checked in Lean. The numerical forest certificate is checked by Python and C++. [Hosted replay](https://github.com/NOELOO6/wild-number/actions/runs/47095267186) · [Exact checker](forest/verify.py)

```sh
python3 cases/two-triple-cuts/forest/verify.py 51 --winning-through 675
```
