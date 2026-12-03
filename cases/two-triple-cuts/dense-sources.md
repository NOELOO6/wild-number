# Choosing a rooted triple with fewer simultaneous obstructions

For a singly labeled rooted triple T={r,a,b} with root mate r, call an outside vertex z **doubly special** if both {r,a,z} and {r,b,z} are rooted. Reducing the number of such vertices improves the [exchange count](planted-root-free-repair.md). The number m below counts *distinct* rooted triples in the deletion.

| Condition at K51 | A singly labeled T can be chosen with | Conditional proportion of planted layouts admitting a root-free exchange that repairs all original failures |
| --- | --- | --- |
| m ≥ 1,242, or any doubly labeled triple exists | No doubly special vertex | More than 725 per million |
| m ≥ 1,226 | At most one doubly special vertex | More than 565 per million |

The exchange may disconnect another color on two or more blocks. The proportions are lower bounds for the chosen T.

## Cycle structure in one matching row

On the ordinary vertices put x*y equal to the mate of the root in the color of xy, and x*x=x. This operation is commutative. Its row Lᵣ(x)=r*x permutes the vertices other than r, with no fixed point. Let Mᵣ pair those vertices by the ordinary edges of the color with root mate r. For T singly labeled at r we have a*b=r. On the other two pairs its labels do not occur. The possible replacements of b in {r,a,b} besides b itself are therefore the predecessor and successor of a in Lᵣ. The analogous statement holds for a. Doubly special points are exactly the common neighbors of a and b in these undirected cycles.

If a triple has two labels, choose notation with r*a=b and r*b=a but a*b≠r. Then (a,b) is a two-cycle of Lᵣ and Mᵣ(a) lies outside that cycle. The triple {r,a,Mᵣ(a)} is singly labeled at r, and its two tips have no common neighbor. More quantitatively, h₂ doubly labeled triples give at least h₂ distinct singly labeled triples without a doubly special vertex. Each such two-cycle supplies two endpoint incidences and a chosen singly labeled triple uses at most two of them. Its root mate is unique.

Now suppose there are no doubles. Every two-cycle of Lᵣ is a triply labeled (Steiner) triple with r, and its tips are paired by Mᵣ. Remove those pairs. If every remaining pair has a common neighbor, its endpoints have distance two along the same cycle. A perfect matching by distance-two moves forces the cycle length to be divisible by four. Its length must be even, and then the matching preserves parity of the cyclic positions, so half the length must also be even. [Lean cycle lemma](DenseSources.lean)

For any odd order n≡3 modulo 4, all n−1 neighbors at r cannot be accounted for by these residual cycles of length divisible by four. Thus each r is in a Steiner triple. If h₃ is their number, 3h₃≥n. Counting the binomial(n,2) labels gives m=binomial(n,2)−2h₃. At n=51 this implies m≤1,241 whenever there is no zero-dual source.

There is also a lower bound on the number of distinct zero-dual sources. A vertex in no multiply labeled triple has neither a two-cycle nor a nonsingly labeled root pair. The same divisibility argument supplies at least one zero-dual source at that vertex. Distinct root mates give distinct singly labeled triples. Together with the two-cycle count, the number is at least max(h₂,51−3(h₂+h₃)). Since h₂+2h₃=1,275−m, this guarantees at least six such sources when m≥1,250, at least twelve when m≥1,261, and at least 51 when m=1,275.

## The case of two common neighbors everywhere

Suppose every singly labeled triple has two doubly special vertices. Doubly labeled triples have already been excluded. In a residual row, two distinct tips sharing both neighbors must be opposite in a four-cycle, and Mᵣ pairs opposite tips. Write the cycle as x₀,x₁,x₂,x₃ in row r, with indices modulo four. The five vertices r,x₀,x₁,x₂,x₃ are closed under multiplication. Indeed row xᵢ contains the successive steps xᵢ₊₂ → r → xᵢ₊₁. It is therefore also a four-cycle. The antipode of r in that row is Mₓᵢ(r)=xᵢ₋₁, which determines all four steps. Every ordinary pair is consequently in one uniquely determined closed triple or five-set. To see uniqueness, in the triple case take the two-cycle at either endpoint, and in the five-set case take the entire row cycle at either endpoint.

Let b₃,b₅ be the numbers of these blocks. Each point meets an odd number of triples since 50 is 2 modulo 4. Thus b₃≥17. Counting pairs gives 3b₃+10b₅=1,275, so b₃ is 5 modulo 10 and is at least 25. The distinct rooted triples number 1,275−2b₃≤1,225. This proves the second selection bound.

## Exchange prices

In the exact charge table for the planted exchange, take only rows with the allowed number of doubly special points. The maximum charge numerators are 446,520,450,685 for zero and 502,738,620,081 for at most one, with common denominator 350,754,275,456,200. Subtraction from the source mass above 1,999 per million gives the two bounds in the table. [Checked prices](PlantedRootFree.lean) · [Reproducible arithmetic](planted_root_free_repair.py)
