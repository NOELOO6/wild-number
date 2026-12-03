# K51 with 976 through 1050 rooted triples

At every prescribed deletion with at most 1,050 distinct rooted triples there is a partition into seventeen triples connecting all 51 colors. This gives the wild number 34 at that deletion. The interval 976–1050 extends the [two-frame moment calculation](joint-socket-bands.md). Its proof covers all feasible values of the duplicate count and subdivision loss in 58 rectangles.

## Matching edges in a region

Fix a root in a proper coloring of K52. Write Q for a set of q ordinary vertices and let z=51−q. Write v for its number of distinct rooted triples, B for their total label multiplicity and r for the number of ordinary six-set labels contained in Q. A color with ordinary root partner u contributes to B exactly the number of matching edges it has inside Q if u lies in Q. In particular B≤q⌊(q−1)/2⌋. Since every ordinary vertex has 75 rooted labels and each pair has three, inclusion–exclusion gives

```
B(Q) = 1275 − 75z + 3 C(z,2) − B(V∖Q).
```

The q colors with root partner in Q have between max(0,q−26) and ⌊(q−1)/2⌋ internal matching edges apiece. The remaining z colors have between max(0,q−25) and ⌊q/2⌋. These two lists of degrees sum to B and C(q,2)−B. The raw six-set label count r is the sum of C(i,3) over all 51 degrees i. For a fixed sum and fixed degree bounds, balancing the degrees minimizes this sum by discrete convexity. Filling the high endpoint with at most one intermediate degree maximizes it. The verifier applies both optimizations inside each root-partner class and covers all B with v≤B≤3v and B−v≤1275−m.

## Where the lost subdivisions occur

For an ordinary six-set S let t be its color multiplicity and a the number of distinct rooted triples it contains. Let e be the number of its ten subdivisions that contain a rooted half. Then 2e≥a and a≤20, so the loss 10(t−1)+e is at least ta/2. Summing over sets contained in Q or over their complement bounds the subdivision loss in each family separately.

Let I be the number of labeled six-set and rooted-triple incidences contained in Q. For a rooted triple T of multiplicity f, there are 45+f colors with three distinct ordinary partners outside T. At most q−3 of these colors map T into Q, since the partner of a fixed vertex of T is distinct in every color. At least 45+f−3z of the colors map T into Q, since each vertex has at most z partners outside. The other colors that can close an ordinary six-set containing T are the 3−f colors having an internal edge of T and an ordinary partner for its third vertex. Each can add at most ⌊(q−4)/2⌋ choices of the further matching edge needed for a six-set. Thus for q≥6,

```
max(0,(45−3z)v+B) ≤ I ≤ min((q−3)v,45v+B) + (3v−B)⌊(q−4)/2⌋.
```

The full incidence count is H=114m−22·1275. The m−v rooted triples outside Q already account for 114(m−v)−22(1275−B) incidences outside Q. Hence any certified upper bound U for I leaves at least max(0,H−U,114(m−v)−22(1275−B)) incidences outside Q. Half that many units of the global subdivision loss X must lie outside. Since the number of clean subdivisions inside Q is 10r minus its own loss, this supplies a larger lower bound. The lower bound on I also improves the upper estimate by deducting at least ⌈I/2⌉ inside Q.

The grouped bounds apply to both the six- and nine-point connected-frame probabilities and to the four-region transfer for exterior bad socket triples. All 1,575 rooted two-color cycle types and the previously established overlap correction are retained. The numerical certificate uses outward rounding throughout. Lean checks the rectangular cover, strict margins and arithmetic of localizing a lost incidence. The structural steps above are given as a written proof. An independent finite check explicitly enumerates the colored six-sets and forbidden subdivisions in 66,152 regions.

```sh
python3 cases/two-triple-cuts/forest/check_grouped_regions.py
python3 cases/two-triple-cuts/forest/verify_joint_socket_bands.py --grouped --cross-check
lean cases/two-triple-cuts/GroupedSocketBands.lean
```

This regional argument was developed with joint_wild. Its first four boxes and all 1,575 alternating-cycle types passed an independent hosted replay. [Full replay and independent regional census](https://github.com/NOELOO6/wild-number/actions/runs/47158702136/job/144439808868)

The next two hosted runs supplied ten rectangles for 1,001–1,025 and 44 for 1,026–1,050. Together the 58 rectangles cover all 24 duplicate-count slabs. The bound includes every proper redraw of 25 Steiner colors, since 425 + 25·25 = 1,050. [First eight shards](https://github.com/NOELOO6/wild-number/actions/runs/47160573967) · [Second eight shards](https://github.com/NOELOO6/wild-number/actions/runs/47160580721)
