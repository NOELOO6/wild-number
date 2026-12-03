# A repair preserving any six chosen colors at K51

For every minimum proper coloring of K51 there is a 34-edge layout connecting all colors except possibly one. On the same layout at least **358** ordinary exchanges repair the failed color if it exists. After seeing the layout, choose any **six** connected colors. At least **ten** of the repairs preserve all six. Choosing five guarantees **68** repairs, and choosing four guarantees **126**. At K52 the same construction gives at least **396** repairs when the singleton can move. The other colors can still lose connectivity in an exchange. [Starting layout and verified forest margin](series-repairs.md)

## Geometry of the two-edge cuts

Contract the blocks for one connected color. Write $b$ for its bridge count. Each nontrivial series class consists of $q$ nonbridge edges, each pair of which jointly disconnects the graph. Removing the class leaves a cycle of $q$ connected pieces. Orient its edges around the cycle. For any two class edges, the two swaps closing their cut join their two heads or their two tails. In particular the ordinary spoiling swaps within this class form two disjoint complete graphs on $q$ sockets. A bipartition of the sockets therefore has at most $2\lfloor q^2/4\rfloor$ cross-shore spoils from the class. This holds even when pieces have internal bridges or the cycle consists of parallel edges. [Two-edge swap criterion](swap-repair.md)

There is a joint restriction on the sizes of all the classes. Let $S=\sum(q-1)$ over the nontrivial classes and let $U$ be the number of triple blocks with three incident bridges. If the contracted graph has $V$ vertices, all of odd degree, then
$$2(1+S+U)\le V.$$
To prove this, partition vertices by their sides of every bridge cut and every cut coming from a pair of series edges. There are $N$ parts. In the cut space over two elements the $b$ single bridges, together with the $q-1$ pairs joining one fixed class edge to each of the others, are independent. Every one of these cuts is a union of parts on each side. The quotient has at most $2^{N-1}$ distinct cuts, so $N\ge1+b+S$.

In this quotient the edges of each class still form a cycle. Its own cuts distinguish its cyclic pieces. For a cut from another class D, a cycle containing a chosen edge of the first class exists after deleting one edge of D. Otherwise the two edges would form a two-edge cut and be in the same class. The cycle contains the entire first class and avoids every member of D. Consequently no such cut separates any two endpoints in the first class. Bridge cuts cannot separate these endpoints either. All edges outside the bridges and nontrivial classes lie within parts. Thus the parity of the boundary degree at each quotient vertex is exactly the parity of its number of bridge incidences.

Write $O$ for the number of quotient parts of odd boundary degree. Summing the original odd degrees in a part shows that its cardinality has this same parity, so $V\ge2N-O$. Each all-bridge triple is isolated as a part by its three bridge cuts, and uses three of the $2b$ bridge incidences. All other odd parts use at least one. Thus $O+2U\le2b$, proving the inequality. This gives $S\le8-U$ on K51, in addition to $S\le17-b$.

## Allocating endpoint losses across a shore

For the selected connected colors it suffices to handle $b\le9$ and $q\le6$, with the exceptional pairings already counted by the cycle census. Consider a shore of $s$ triples, with $u$ all-bridge triples and $e$ ordinary bridge endpoints. Every other triple has at most one bridge endpoint. Hence $3u\le e\le s+2u$. The other shore has $f=2b-1-e$ ordinary bridge endpoints and at least $v=\max(0,\lceil(f-(17-s))/2\rceil)$ all-bridge triples. The subtraction of one omits the root socket.

Orient the bridge tree away from the singleton. For each bridge other than the root bridge, it is the endpoint toward the root whose spoiling partner on the root bridge would be the singleton itself. Hence at most $b$ ordinary bridge endpoints can have the full $b-1$ ordinary spoiling partners. In each all-bridge triple two outward edges use their rootward endpoint there, costing at least two partners in the ordinary count. Each pair of all-bridge triples on the same shore accounts for four internal spoiling swaps, or eight incidences. The lost partners involving the singleton are disjoint from these internal swaps. The number of crossing bridge spoils is at most the minimum of
$$
(b-1)^2-4\bigl[\tbinom u2+\tbinom v2\bigr],\quad
e(b-1)-8\tbinom u2-\max(2u,e-b),\quad
f(b-1)-8\tbinom v2-\max(2v,f-b).
$$

For series spoils take the smaller of the two shore endpoint bounds $5(3s-e)$ and $5(3(17-s)-f)$ and the maximal clique-cut contribution. To compute the last value allocate at most $\min(17-b,8-u-v)$ units among classes of size $2\le q\le6$, charging $q-1$ units and allowing $2\lfloor q^2/4\rfloor$ spoils for each. Maximize the sum of the bridge and series bounds over $u,e,b$. For shores of three through eight triples the respective caps are **58, 72, 80, 84, 86, 90**.

For the possible two-component failure, write D for the cap corresponding to its smaller shore. The exact bridge census of this matching excludes the 764,559,125,220,939,609,907,906,560,000 pairings failing any of $R\ge358$, $R\ge4D+126$, $R\ge5D+68$, $R\ge6D+10$, or $T\ge396$. The two previously verified connected-color exception charges plus this new count, multiplied by 51, cost less than twice the global forest margin of 25,200 per million. The same one-failure argument therefore supplies a layout where all the requirements hold together. [Cycle and bridge exception counts](series-repairs.md#five-colors-chosen-after-the-layout) · [Forest replay](https://github.com/NOELOO6/wild-number/actions/runs/47097673046)

Lean checks the rank-budget and clique-cut arithmetic in its kernel, the six caps and weak population by native evaluation, and the strict final budget in its kernel. Python separately checks the numerical budgets and compares the clique property and rank bound against explicit graph deletions and socket exchanges on 105 connected pairings at three sizes. [Lean calculations](SeriesGeometry.lean) · [Independent checker](shore_geometry.py)
