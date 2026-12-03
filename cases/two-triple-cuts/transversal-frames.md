# Three-by-three re-splits and their minimal obstructions

Open three labeled triples completely and keep every other block and every edge
of each color matching. The nine points in the opened triples are the sockets.
Assume that identifying all nine sockets makes every color graph connected.
For each color, the components of the opened graph then all meet at least one
socket and partition its nine sockets into equivalence classes. A balanced
transversal is a subdivision into three triples with one socket from each old
triple in every new triple. There are 36 transversals and 27 possible new triples.

Call a new triple bad if it is a union of entire opened classes in at least one
color, and let B be the set of distinct bad triples. **A transversal simultaneously
connects all colors exactly when its three triples avoid B.** Indeed, after the
new triples are contracted, every component contains one of three resulting
vertices. The graph disconnects precisely when one of these three vertices is
isolated from both others. This is exactly the asserted union-of-classes
condition. [Lean cut equivalence](TransversalFrame.lean)

The minimal sets meeting all 36 transversals have the following distribution.

| Number of bad triples | 9 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Minimal obstructions | 9 | 81 | 1,323 | 459 | 3,510 | 1,782 | 54 |

Each size-nine obstruction consists of all nine triples at one socket. The
only minimal obstructions with at most five incident bad triples at every
socket are 27 parity obstructions of size 13. Choose one special socket in
each row and forbid exactly the triples containing an odd number of special
sockets. A transversal using only the other triples would contain an even
total of special sockets, whereas there are three.

Consequently at least one common completion exists whenever any of the
following holds.

- At most ten triples are bad and no socket is in nine of them.
- Every socket is in at most four bad triples.
- Every socket is in at most five, and B contains no full parity obstruction.

For the complete census, the checker branches on the three entries of a
currently unhit transversal. At a leaf it tests inclusion minimality by the
existence, for each selected entry, of a transversal hitting that entry only.
Pruning lower bounds count disjoint remaining transversals and account for
one triple meeting at most four. A minimal set cannot have 21 or more
entries. With at most six entries outside it, a witness for each selected
entry must designate two outside entries. A pair of disjoint outside entries
determines at most one third entry, hence at most fifteen selected entries
could have witnesses. The checker also verifies closure of the resulting
collection under row swaps and row-value permutations.

Run the following from this directory.

```sh
python3 check_transversal_frames.py
```

The independent small-graph test rebuilds the 36 graphs from each randomly
chosen family of socket equivalences. A second test constructs the cyclic
K51 coloring directly. One frame originally fails in five colors. Five
distinct tripartite triples obstruct choices, and 17 of the 36 re-splits
make all 51 colors connected. Its 36 outcomes are checked by reconstructing
the full graphs from all unchanged triples and matching edges. These checks
exercise the all-color criterion on a concrete dense coloring. The degree
bounds above are hypotheses for a general local frame.
