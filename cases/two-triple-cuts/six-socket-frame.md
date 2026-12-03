# Re-splitting two triples after a short-only repair

Let $L$ have a sole failed matching $c$, and let an ordinary exchange
between two triples give a layout $H$ which repairs $c$. Assume each
matching that fails at $H$ has a component with just one or two ordinary
triples, smaller than its complement. The bridge-marked K51 destination
estimate guarantees at least eleven choices of $H$ from some $L$ under
the no-winning-layout hypothesis. The following argument applies to each
such choice independently.

## The ten re-splits

Fuse the two changed triples into one six-point block. Each matching was
connected on $L$ or on $H$, so every matching is connected after the
fusion. For a given matching, open this six-point block completely, keeping
its matching edges and all other layout identifications. Each remaining
component meets at least one of the six marked points. Record the resulting
partition of these points by connectivity.

A balanced split into two unlabelled triples disconnects the matching
exactly when either triple is a union of classes of this partition. In
fact, every point is attached to a marked point. Restoring the two triples
joins all components exactly when some class joins the two sides. In the
other case there are exactly two components, with one restored triple in
each.

Write $n_i$ for the number of classes of size $i$. There are
$\binom{n_1}{3}+n_1 n_2+n_3$ three-point unions. Complementation pairs
them. Among the ten balanced splits, the number forbidden to a given
matching is therefore 0, 1, 2, 4, or 10. The last case requires six
singleton classes and cannot occur in this frame because each matching was
connected on at least one of $L,H$. The independent checker enumerates
all 203 set partitions. Exactly 52, 90, 45, 15, and 1 have respectively
0, 1, 2, 4, and 10 forbidden splits.

## A second exchange leaves at most two old failures

Use $A,B$ for the two changed triples of $H$. A matching failing at
$H$ has exactly two components by the fused-block argument. Each contains
one of $A,B$. Its smaller component therefore has a unique marked triple.
The root singleton belongs to a one-triple component, since every closed
matching shore has even cardinality. A two-triple component excludes the
root by the same parity argument. Thus the short component has exactly
two contracted layout vertices in either case.

Now exchange any $u\in A$ and $v\in B$. In the contracted graph this
removes a selected matching edge from each of the two old components and
reconnects their ends crosswise. A loop has a zero-length bypass. If one
selected edge has a bypass, cutting it leaves that component connected.
The two new edges attach the one or two remaining pieces of the opposite
component to it. Hence persistence requires both selected edges to be
bridges.

If the small component contains $A$, its bridge at $u$ must be the
only matching edge from $A$ to the other contracted vertex. Therefore
the other two points of $A$ match each other. Their edge determines a
unique color in a factorization. If the small component contains $B$,
the same reasoning gives the color of the pair $B\setminus\{v\}$.
Consequently, every second exchange leaves at most two of the old failed
colors disconnected. Re-splitting can disconnect colors that were
connected at $H$.

## Two alternatives retain at most one old failure

The nine exchanges form a three-by-three array indexed by $u\in A$
and $v\in B$. A color based at $A$ that can persist anywhere must
use an internal matching edge in $A$. Its only possible row is indexed
by the remaining point. Each row has at most one such color. The
corresponding column statement holds for $B$.

For one row color, the forbidden splits consist of $H$ and its
persistent entries in that row. The spectrum above therefore permits
zero, one, or three entries. The inverse exchange returns to $L$ and
repairs every failure of $H$. Its row therefore contains at most one
persistent entry of the row color. Among the other two entries in that
row at least one can retain only a column color. The inverse column
likewise has another entry retaining at most a row color. These are two
distinct noninverse exchanges in the same frame, each of which retains
at most one of the failures of $H$.

At least one of these two exchanges also preserves connectivity of the
originally failed color $c$. If $c$ forbids at most two splits, the
inverse already accounts for one, leaving at most one other. If $c$
forbids four, its opened socket partition consists of one pair and four
singletons. Its pair has an endpoint in each of $A,B$ since $H$ connects
$c$. Write $(a,b)$ for its endpoints. An exchange brings the two endpoints
together precisely in row $a$ outside column $b$, or in column $b$
outside row $a$. The inverse lies on one arm of this cross. The
perpendicular line through it contains no other forbidden split for $c$.
The guaranteed exchange on this line therefore keeps $c$ and leaves at
most one of the short failures from $H$.

## Verification

`SixSocketFrame.lean` proves the cut characterization for an arbitrary
equivalence relation with a marked point in each class, the finite
coefficient spectrum, the two-component exchange lemma, the local
matching and two-color cardinal bound, and the inverse-row and
inverse-column count, and the persistence of connectivity of $c$ on at least one alternative. The graph identifications that specialize these
lemmas to a short-only layout are given above. The formal results use
ordinary Lean kernel reduction.

`python3 check_six_socket.py` independently reconstructs both graphs for
all 945 matchings on ten points and 2,500 deterministic samples at each
of sixteen and twenty-two points. It checks 55,590 balanced splits and
2,853 exchanges having the specified short component. In all 163 cases
where an old failed matching persisted, the other two points of its
marked triple were matched to each other.
