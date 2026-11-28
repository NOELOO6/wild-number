# Concentrating the remaining K15 cuts at one triple

In every minimum proper coloring of K15, one can choose five triples and designate one of them, $B$, so that every disconnected color has exactly two components. Its six-point component is $B$ together with one of three exterior triples. All fifteen colors clear every root cut. In particular, there are at most three distinct failed cuts, even when several colors fail. This also applies on K16 with a prescribed root left as a singleton. [Cut classification](README.md#two-types-of-failure)

The construction works on **every admissible seven-point set**. At least 1,540 such sets pass through any prescribed root. Here admissible means that no color has three matching edges in the seven after K15 is completed to a one-factorization on sixteen points. [Seven-point count](../../k16/seven-count.md)

## Cutting the number of possible failures

Write the seven as $z\cup A\cup B$, where $z$ is the root and $A,B$ are triples. The exterior $Y$ has nine vertices. Call a split clean if neither starting triple is closed together with the root in any color. On $Y$, mark a triple $T$ when the matching of some color closes one of these sets:

1. $z\cup T$,
2. $Y\setminus T$,
3. $A\cup T$.

An exterior partition avoiding these marks provides the desired layout. Admissibility rules out a closed $A\cup B$. The first two marks exclude every exterior root cut and every cut separating two exterior triples. The third excludes the cuts involving $A$. In each color, two different closed pairs of blocks must be disjoint, since their intersection would otherwise be a single odd block closed by a matching. Hence a failed color has only one closed pair, and has exactly two components. A single tree in each triple uses ten wild edges.

There is also a version for **every clean split on every admissible seven**, without a missing-color restriction. Keep just the first two marks. Some exterior partition clears both kinds of marks even after **any six additional exterior triples** have been forbidden. In particular there are at least seven such exterior partitions. Otherwise choosing one triple from each would forbid them all.

## Choosing the orientation

Let $x$ be the number of absent colors in the seven, $h$ the number with two internal edges including the root edge, and $d$ the number with two internal edges, both ordinary. Then $d+h=6+x$ by counting the 21 edges. A rooted double has an ordinary triple of endpoints and can spoil at most one of the ten unordered splits. Consequently at least $10-h\ge4$ splits are clean.

For an ordinary double mark the pair of ordinary vertices **unused** by its two edges. It contributes to $g_A$ when this pair lies in $B$, to $g_B$ when it lies in $A$, and to $j$ when its ends are separated. Thus $d=g_A+g_B+j$. A contribution to $g_A$ consists of one edge within $A$ and one from $A$ to $B$.

Let $u_A$ count all three kinds of marks, once per marking color. Let $h_B$ count rooted doubles whose ordinary triple meets $B$ in two vertices. For a clean split the following identities hold:

$$u_A=42+2x-h-2g_A-g_B-h_B,\qquad u_A+u_B=66+x+3j.$$

For the first, the contribution to $u_A+2g_A+g_B+h_B+h-2x$ from one color is its number of root-to-$B$ edges plus four times its $A$-internal edges, three times its $B$-internal edges and twice its $A$-to-$B$ edges. These sum to $3+12+9+18=42$. The matching check tests the identity before summation. On swapping $A,B$, their rooted counts add to $h$, which gives the second formula. [Lean identity](OneSided15.lean)

The finite estimates below establish that $g_A\ge1$ suffices, regardless of $x$. For $x\le2$, a split also works in orientation $A$ whenever $u_A\le36$. To see these conditions supply a split, consider $d$.

- If $d\le2$, then $x\le d$ because $h\le6$. On any clean split the cheaper orientation has at most $\lfloor(66+x+3d)/2\rfloor\le37$ labels. The only exception to the 36-label test has $x=d=j=2$, $h=6$ and both orientations cost 37. The last estimate below covers it.
- Suppose $d\ge3$ and $x\le2$. Then $h\le5$. Any fixed unused pair lies in one of the two halves in exactly four splits. For two different unused pairs, their two families of four splits overlap in one split if the pairs meet and two splits if they are disjoint. Their union has at least six splits, so at least one is clean. Orient that split to put an unused pair in $B$.
- If all unused pairs coincide, all $d$ ordinary doubles are on the same four vertices $W$. The six edges of $W$ support at most three such colors, so $d=3$ and all six edges are used. Write the unused pair as $p,q$. The four splits keeping $p,q$ together are indexed by $w\in W$, with one half $pqw$. No rooted double can close the triple on the other three vertices of $W$, since every edge there is already used by an ordinary double. To close $pqw$, a rooted double must use the edge $pq$, the root edge $zp$, or the root edge $zq$. Each belongs to only one color, so at most three of the four splits are spoiled.

The second and third arguments also apply without the $x\le2$ restriction whenever $d\ge3$ and $h\le5$.

## The finite estimates

The existing catalogue contains all minimal blockers of size at most 43 on nine points, up to relabeling. A blocker meets each of the 280 exterior partitions. To prove a completion exists it suffices to rule out containment of every entry within the relevant budget. All triple weights below are nonnegative. [Catalogue and coverage](../endgame/)

For a subset of $k$ exterior points, weight each marked triple by its intersection size using the row's four weights. For each single-matching representative, Lean checks that the sum of its edge prices, a constant per color and the stated resource prices covers its marked weight. The representatives group the vertices into the root, $A$, $B$, the chosen subset and its complement. Adding over all colors charges every edge of K16 once. The resources are the number of labels, the number of missing colors and a subtraction for each contribution to $g_A$. A separate representative check uses individual prices on the nine exterior vertices. [Subset prices](one-sided-coarse.txt) · [Individual prices](one-sided-individual.txt) · [Lean matching and blocker checks](OneSided15.lean)

| Family | Label or size bound | Catalogue test |
| --- | ---: | --- |
| The first two kinds of marks, plus six arbitrary exclusions | $31+6=37$ | Four prices. The extra six triples cost at most six times the largest weight. |
| All three kinds, with $g_A\ge1$ | 42 | The constant-weight bound and thirteen subset prices suffice. |
| All three kinds, $x\le2$ and $u_A\le36$ | 36 | Subset prices and one individual price exclude every possible blocker. |
| All three kinds in the exceptional two-double case | 37 | Subset prices and individual prices for the matching signatures exclude every possible blocker. |

For the last line, both root sides contain three rooted doubles with two of their ordinary endpoints on that side. Let $a$ count root-to-$A$ doubles whose ordinary edge crosses from $A$ to $B$. Then there are also $a$ root-to-$B$ doubles with a crossing edge and $3-a$ of each type with an internal edge in the opposite triple. Of the two ordinary doubles, let $k$ have one internal edge in each starting triple. The other $2-k$ each have two crossing edges. The single ordinary colors have respectively $a-k$, $a-k$ and $5-2(a-k)$ edges of types within $A$, within $B$ and crossing. Two colors are absent. Nonnegativity leaves eight possible $(a,k)$, all tested. The prices depending on these signatures are summed with their exact multiplicities. Lean's native evaluator checks the prices and catalogue tests. The choice of the split and the passage to graph connectivity are the written arguments above.

Run `./verification/replay.sh k15` from the repository root.

## Extending the construction to every admissible seven

It remains to consider $h=6$ and $d\ge3$. Here $x=d$ and the ordinary edges of the doubles give $2d+6\le15$, so $d$ is three or four. A clean split keeping any unused pair together is already covered by the $g_A$ test. The argument for identical unused pairs also still applies.

Suppose no clean split keeps an unused pair together. If two distinct unused pairs meet, at least seven splits keep one of them together, more than the six that the rooted doubles can spoil. Thus the distinct unused pairs are disjoint. Choose two of them and pair the two remaining vertices. Six splits keep at least one of the first two pairs together, so the six rooted doubles must spoil precisely those six splits. The other four are clean. Each takes one vertex from every one of the three disjoint pairs on each side.

Each rooted double has one ordinary edge. If it is one of those three pairs it crosses in all four clean splits. Every other edge crosses in two. There are six such ordinary edges, hence at least twelve crossings across the four splits. Choose one with at least three. Let $a$ of its rooted doubles have their root mate in $A$ and an ordinary edge crossing, and $c$ have their mate in $B$ and an edge crossing. Orient it so $a\le c$. We have $a+c\ge3$.

All $d$ ordinary doubles meet each side twice. Write $k$ for the number with one internal edge in each side. The others have two crossing edges. Among the rooted doubles, $3-a$ have the root mate in $A$ and the ordinary edge within $B$, and $3-c$ have the root mate in $B$ and the ordinary edge within $A$. The remaining single ordinary edges have multiplicities $c-k$ within $A$, $a-k$ within $B$ and $9-a-c-2(d-k)$ between them. There are $d$ absent colors. These give fourteen feasible signature profiles. In this orientation the label count is $33+2d+a-c\le41$.

For each profile, eight subset prices and two individual prices suffice to exclude every catalogue blocker within its label count. Each price allows an additive term depending on the matching's interior signature. The total of those terms is known from the displayed multiplicities. Lean checks each matching inequality and all 753 profile and blocker combinations within their budgets. This proves the claimed concentration of failed cuts for **every admissible seven**, at least **1,540 starts in every coloring**. [Lean checks](EverySeven15.lean) · [Subset prices](every-seven-coarse.txt) · [Individual prices](every-seven-ind.txt)
