# Deletions without an alternating square or an ordinary alternating six-cycle

Fix the deleted vertex in a one-factorization of K52. Suppose that the union of any two colors has no four-cycle and that every six-cycle in such a union contains the deleted vertex. Then its K51 coloring has a connected layout of seventeen triples, and its wild number is 34.

This includes every deletion of every one-factorization whose two-color alternating cycles all have length at least eight. The matchings may have disconnected unions.

The [Hamiltonian factorization proof](hamiltonian-factorizations.md) uses the two-color cycle type only in its different-color moment term. The present hypotheses still force all 1,275 rooted triples to be distinct and all ordinary closed six-sets to have one label. The component on the deleted vertex may have half-length three or greater. Each other component has half-length four or greater. The 221 rooted integer partitions of 26 with these properties form the complete list of possible pair types.

The transfer checker takes the maximum of the directed/reverse shared-pair bounds over all 221 types in each of the 17 feasible parameter intervals. It reuses exact cycle-mask counts and rounds the two regional shore counts upwards to a denominator of one billion before multiplying them. The sum of the resulting different-color and same-color upper bounds falls strictly below 150 times the lower bound on connected frames. The least certified surplus is 0.010030256. The same blocker argument therefore supplies a winning layout.

Run `python3 cases/two-triple-cuts/forest/verify_hamiltonian.py --no-squares` from the repository. The standard-library replay checks the rational plane certificates and compares every outward-rounded interval price with the Lean table. The finite arithmetic is checked again in `SparseCyclePairs.lean`.

The two-color transfer and the no-square extension were developed by the collaborating joint_wild agent. Interchanging residue representatives 7 and 32 in Wolfe’s starter gives an explicit example with 550 non-Hamiltonian pairs. Its 52 deletion witnesses are covered by the separate lift census. [Starter lifts](wolfe-lifts.md)
