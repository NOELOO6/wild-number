# An involution fixing two vertices

In a one-factorization of K16, suppose an involution fixing two vertices permutes the colors. It exchanges the other fourteen vertices in seven pairs, called rings. **At least two of the seven exchanged color pairs must attach the fixed vertices to different rings.** More precisely, only 21 signed cycle types for the two fixed-vertex stars survive a parity condition. The unrestricted two-fixed-vertex case for K15 remains open.

## A parity condition in all orders

Write a and b for the two fixed vertices and m for the number of rings. There is exactly one fixed color. It joins a to b and joins the two vertices of every ring. All other colors form exchanged pairs. Choose a low and a high endpoint in each ring. From each color pair select the color whose edge at a meets a low endpoint. This selects m colors and labels them by the m low endpoints. [Fixed-color and moving-edge theorems](../order-four/TwoFixedRigidity.lean)

Let B count the high endpoints joined to b by a selected color. Each high endpoint has degree m in the selected matchings. Let T count selected edges between two high endpoints. Between any two distinct rings there are two mixed high-to-low edges. The involution interchanges them, so exactly one has a selected color. No edge inside a ring is selected. Counting incidences at the high endpoints gives

$$m^2=2T+\binom{m}{2}+B.$$

The kernel checks the doubled identity for an arbitrary proper factorization in the normalized coordinates. The normalization labels the vertices by a, b and the pairs of endpoints, labels the fixed matching separately, and names each other color by its partner at a. [Lean proof](TwoAxisRings.lean)

At K16 the identity gives B even for **every choice of low endpoints**. If all attachments from a and b use the same ring in each color pair, they must use opposite endpoints there, and B would be seven. The rings seen from b form a permutation of those seen from a, so a single displaced ring is also impossible. At any order where all attachments stay in their own rings, the same identity requires four to divide m(m−1).

## Deleting a fixed vertex

Any winning five-triple partition after deleting a must break the involution. In an invariant partition the block containing b would be invariant, since b is fixed. Adjoining a to that block gives a closed cut in the unique fixed matching. The edge ab stays inside, and every other point of the block has its partner at its reflected point, also inside. The Lean theorem `invariant_axis_block` proves this for any invariant block containing b, at every order. Its hypotheses are stated directly for the original coloring and its automorphism. [Kernel proof](TwoAxisRings.lean)

## Finite input for further search

For each vertex x in a ring, follow the color of ax to its partner at b. The resulting permutation of the fourteen vertices commutes with the involution. It is determined by a permutation of seven rings and one bit per ring recording whether the endpoint label changes. A fixed ring must change endpoint. Relabeling the two ends of a ring toggles the two incident bits along its permutation cycle. Thus the cycle length and the parity of the changes around the cycle classify each cycle up to relabeling. Cycles of equal length and parity may be permuted. The parity theorem requires an even number of cycles with odd parity.

Direct enumeration gives 391,285 labeled star assignments in 45 signed cycle types before the parity test. It leaves 195,642 assignments in 21 types. These counts describe necessary conditions for a full coloring. For each surviving type one may mark either an axis or an endpoint in a cycle of a given length and parity. Simultaneously reversing a cycle conjugates its signed permutation to its inverse after endpoint relabeling, so swapping a and b gives equivalent fixed-vertex marks. Rotating a cycle and exchanging all its endpoint labels makes its vertices equivalent as marked star data. This gives 21 fixed and 49 moving marked types. The counts and the signed cycle class sizes can be replayed with the [enumerator](star_types.py).
