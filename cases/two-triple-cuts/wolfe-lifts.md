# Deletions of 4,096 labeled lifts of Wolfe’s starter

Start with Wolfe’s even starter of K52. For each residue i modulo 25 one may interchange i and i+25 in the base matching, keeping the two infinity vertices fixed. Retain the choices that still define a one-factorization when the base matching is translated around the fifty finite vertices. Complementary choices are related by translation by 25. Fixing residue 24 gives 4,096 choices. Each resulting coloring has wild number 34 at K52 and at every vertex deletion. The count is of normalized labeled choices. Several may describe isomorphic factorizations. [Original starter and credits](wolfe52.md)

For d between 1 and 12 exactly two starter edges have undirected difference d modulo 25. Their undirected differences modulo 50 are d and 25−d. Interchanging just one endpoint residue of an edge exchanges these two differences. The two edges therefore keep different lengths precisely when the total number of interchanged endpoint incidences on them is even. This gives twelve parity equations on the 25 residue bits. The secondary checker enumerates the 8,192 distinct XOR combinations of these equations and the equation fixing residue 24. Thus the normalized solution space has dimension 12. Opposite sheets and the infinity edges then complete the usual bipyramidal factorization.

For each of the 4,096 masks the search records three partitions into seventeen triples, for deletions 0, 50 and 51. Translation covers every finite deletion. The checker tests all 51 colors after each representative deletion, contracting the triples and testing connectivity. Two lines per triple therefore attain the universal lower bound of 34. Altogether the 12,288 recorded witnesses cover 212,992 labeled deletion instances. The largest search trial indices are 70, 105 and 84 respectively, starting at zero.

One explicit lift interchanges 7 and 32. It has 725 Hamiltonian color pairs out of 1,275, and no pair contains a cycle of length four or six. The other 550 pairs make this a concrete test for extending the perfect one-factorization proof to longer alternating cycles.

Run the following commands from this directory. The search uses union–find, and the independent checker uses graph traversal on seventeen blocks. The three layouts and the exact graph theorem for Wolfe’s original coloring also have a separate Lean proof. [Search](wolfe_lifts.cpp) · [Independent checker](check_wolfe_lifts.py) · [Direct Lean theorem for the original starter](Wolfe52.lean)

```sh
c++ -O2 -std=c++20 wolfe_lifts.cpp -o /tmp/wolfe-lifts
/tmp/wolfe-lifts /tmp/wolfe-receipts.txt
python3 check_wolfe_lifts.py /tmp/wolfe-receipts.txt
```
