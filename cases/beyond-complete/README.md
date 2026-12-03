# Wild Numbers Beyond Complete Graphs: Matroid Duality, Independence Bounds, Hypercubes, Asymptotic Ratio 3/2, and Complexity

## Overview

The Wild Number Conjecture of Dawkins, Nappo, Tong, and Zimbizi (`arXiv:2610.22142`) asserts that for every complete graph $K_n$ ($n \ge 3$), the wild number $\mathrm{wld}_\rho(K_n) = \lfloor 4\lceil n/2 \rceil / 3 \rfloor$ depends **only** on $n$ and is independent of the chosen minimum proper edge coloring $\rho$.

This directory develops a complete structural, extremal, and complexity theory of wild numbers $\mathrm{wld}_\rho(G)$ for arbitrary edge-colored graphs $G$. All main theorems are machine-checked with zero `sorry` and standard axioms only in Lean 4 / Mathlib (`BeyondComplete.lean` and `GeneralWildTheory.lean`), backed by exact zero-float Python verification (`check_beyond_complete.py`, `check_general_theory.py`).

---

## Core Results (`BeyondComplete.lean`)

1. **Universal 1-Factorization Lower Bound (`one_factor_universal_lower`):** For every $\Delta$-regular Class-1 graph $G$ on $2N$ vertices ($\Delta \ge 2$) and every 1-factorization $\rho : E(G) \to \{1, \dots, \Delta\}$,
   $$\mathrm{wld}_\rho(G) \;\ge\; N - 1 + \left\lceil \frac{N - 1}{\Delta - 1} \right\rceil.$$
2. **Exact Coloring-Independence for All Complete Bipartite Graphs / Latin Rectangles (`complete_bipartite_lower`, `complete_bipartite_upper`):** For every $1 \le a \le b$ with $b \ge 2$ and every minimum proper $b$-edge-coloring $\rho$ of $K_{a,b}$, $\mathrm{wld}_\rho(K_{a,b}) = b$.
3. **Failure of Coloring-Independence on Classic Vertex-Transitive Graphs:**
   - **$K_4 \square K_2$ (8 vertices, 4-regular, vertex-transitive, Class 1):** $\mathrm{wld}_{\rho_{\mathrm{twist}}} = 4$ vs. $\mathrm{wld}_{\rho_{\mathrm{prod}}} = 5$ (`k4_x_k2_prod_ge_five`).
   - **Petersen graph (10 vertices, 3-regular, $\chi' = 4$):** Equitable minimum 4-colorings split between $7$ and $8$.
4. **Linearly Unbounded Gap on 4-Regular, 2-Connected, Class-1 Graphs (`mono_ring_lower_bound`, `unbounded_coloring_gap`):** On the $16k$-vertex ring $G_{2k}$, $\mathrm{wld}_{\rho_{\mathrm{mono}}}(G_{2k}) \ge 12k - 2$ while $\mathrm{wld}_{\rho_{\mathrm{twist}}}(G_{2k}) \le 11k - 1$, giving a strictly linear gap $\ge |V|/16 - 1 \to \infty$.

---

## General Structural, Extremal & Complexity Theory (`GeneralWildTheory.lean`)

### 1. Matroid-Intersection Duality & Universal Proper-$k$-Coloring Lower Bound
- **Fractional Dual LP Lower Bound (`fractional_dual_lower_bound`):** For every graph $G$, arbitrary $k$-edge-coloring $(E_1, \dots, E_k)$, and nonnegative color weights $y_c \ge 0$, every wild set $W \subseteq E(G)$ obeys
  $$\left(\sum_{c=1}^k y_c\right) |W| \;\ge\; \sum_{c=1}^k y_c \big(\kappa(E_c) - 1\big) + \sum_{e \in W} y_{c(e)}.$$
- **Universal Proper-$k$-Coloring Bound (`universal_proper_k_lower`):** For ANY graph $G$ (regular or irregular, Class 1 or Class 2) and ANY proper $k$-edge-coloring ($k \ge 2$),
  $$\mathrm{wld}_\rho(G) \;\ge\; \left\lceil \frac{k(|V| - 1) - |E|}{k - 1} \right\rceil.$$
- **2-Color Weak Duality / Edmonds Min-Max (`two_color_weak_duality`):** For $k = 2$, the wild number is a 2-matroid intersection problem ($\mathcal{M}(G/E_1)^* \cap \mathcal{M}(G/E_2)^*$, solvable in polynomial time), obeying the exact lower bound
  $$\mathrm{wld}_{(E_1, E_2)}(G) \;\ge\; \max_{A \subseteq E} \Big(\kappa(E_1 \cup A) + \kappa(E_2 \cup (E \setminus A)) - 2\Big).$$

### 2. Universal Independence-Number Lower Bound, Dual Upper Bound, & Ratio Ceiling $< 2$
- **Independence-Number Lower Bound (`independence_lower_bound`):** For every graph $G$ ($|V| \ge 3$) and proper $k$-edge-coloring $\rho$, let $V_{\mathrm{full}}(\rho)$ be the set of vertices incident to all $k$ colors. Because no component of $(V, W)$ can have size $2$ (`no_size_two_component`) and every size-1 component of $(V, W)$ in $V_{\mathrm{full}}(\rho)$ must be mutually non-adjacent (`isolated_full_vertices_independent`),
  $$\mathrm{wld}_\rho(G) \;\ge\; \left\lceil \frac{2\big(|V| - \alpha(G[V_{\mathrm{full}}(\rho)])\big)}{3} \right\rceil.$$
  This single theorem unifies the $4/3$ barrier on $K_{2m}$ and $K_{2m-1}$, every Class-2 regular graph, the Petersen graph, complete multipartite graphs, and $K_{2m} \square K_2$.
- **Non-Separating Independent Set Upper Bound (`non_separating_indep_connects_all`):** For every 1-factorization $\rho$ of a graph $G$ and every independent set $S$ such that $G - S$ is connected, any spanning tree of $G - S$ is simultaneously wild for EVERY 1-factorization $\rho$, proving $\mathrm{wld}_\rho(G) \le |V| - |S| - 1$.
- **Universal Ratio Ceiling & Exact $3/2$ Optimality (`universal_matching_half_lower`, `class_two_universal_ratio_lt_three_halves`, `non_separating_max_indep_ratio_lt_three_halves`, `low_degree_class_one_lower`):**
  - Across ALL connected graphs and proper matchings: $\mathrm{wld}_\rho(G) \ge |V| / 2$ and $\mathrm{wld}_\rho(G) \le |V| - 1$, giving universal ceiling $< 2$.
  - **Every connected Class-2 graph ($|V| \ge 3$):** $V_{\mathrm{full}}(\rho) = \emptyset \implies \mathrm{wld}_\rho(G) \ge \lceil 2|V|/3 \rceil \implies$ strict universal ratio ceiling **$< 3/2$**!
  - **Every Class-1 graph with a non-separating max full-degree independent set $S \subseteq V_{\mathrm{full}}$:** combining `independence_lower_bound` with `non_separating_indep_connects_all` gives strict ratio ceiling **$< 3/2$**!
  - **Every low-degree Class-1 graph ($\Delta \in \{2, 3, 4\}$):** `low_degree_class_one_lower` yields $\Delta = 2 \implies$ ratio $\to 1$, $\Delta = 3 \implies$ ratio $\le 4/3 + o(1)$, $\Delta = 4 \implies$ ratio $\le 3/2 + o(1)$!
  - **Exact Universal Coloring-Independence of the Octahedron $K_{2, 2, 2}$ (`octahedron_universal_wild_three`):** For **every** 1-factorization $\rho$ of $K_{2, 2, 2}$, $\mathrm{wld}_\rho(K_{2, 2, 2}) = 3$.

### 3. Hypercubes $Q_d$: Exact Coloring-Independence on $Q_4$, Canonical Exactness on $Q_5, Q_6$, & Extended Hamming Core on $Q_8$
- **Universal Even-Core Criterion (`hypercube_even_core_connects_all`):** If $M \subseteq Q_d^{\mathrm{even}}$ is connected in the Hamming-distance-2 graph and covers all $2^{d-1}$ odd vertices of $Q_d$, then a spanning tree $T$ of $Q_d^{\mathrm{odd}} \cup M$ of size $2^{d-1} + |M| - 1$ is wild for **EVERY** 1-factorization $\rho$ of $Q_d$ simultaneously!
- **Universal Exactness on $Q_2, Q_3, Q_4$ (`hypercube_Q4_lower`, `hypercube_Q4_all_1fac_upper`):** For **every** 1-factorization $\rho$:
  $$\mathrm{wld}_\rho(Q_2) = 2, \qquad \mathrm{wld}_\rho(Q_3) = 5, \qquad \mathrm{wld}_\rho(Q_4) = 10$$
  (showing hypercubes maintain universal coloring-independence through $d = 4$, in sharp contrast to $K_4 \square K_2$ breaking at 8 vertices).
- **Exact $Q_5$ 19-Edge Structural Barriers & Twisted Hamiltonian-2-Factor Witness (`hypercube_Q5_nineteen_color_rigidity`, `hypercube_Q5_no_single_tree_nineteen`, `matching_cut_lower_bound`, `hypercube_Q5_all_two_comp_even_cores_cut_le_four`, `hypercube_Q5_twisted_ham_exact_nineteen`):**
  - *Color-Count Rigidity:* Every 19-edge wild set on ANY 1-factorization of $Q_5$ (or any 32-vertex 5-regular Class-1 graph) must have unique color-count multiset $(4, 4, 4, 4, 3)$.
  - *Complete 1-Component (Single-Tree) Impossibility:* **NO** 12-vertex independent set $I \subset V(Q_5)$ (pure-parity OR mixed-parity across all 65,536 even subsets!) leaves $Q_5 - I$ connected — proving NO single-tree 19-edge wild set exists for ANY 1-factorization of $Q_5$ ($Q_5$ is the exact first hypercube dimension where single-tree constructions fail after succeeding universally on $Q_2, Q_3, Q_4$).
  - *Complete 2-Component Even-Core Cut Barrier:* By `matching_cut_lower_bound`, any 2-component wild set leaving isolated vertices requires $\ge 5$ directly crossing edges across its two closed components $C_1 \sqcup C_2$. Exhaustive pure-kernel verification across all 1,365 5-vertex even sets containing `0` (all 175 dominating sets, all 775 connected splits) proves the cut upper bound $\sum_{u \in N(M_1) \cap N(M_2)} \max(\deg_{M_1}(u), \deg_{M_2}(u)) \le 4 < 5$, ruling out ALL 2-component 19-edge even-core forests for EVERY 1-factorization of $Q_5$!
  - *Twisted Hamiltonian-2-Factor Witness:* Explicit kernel-certified 19-edge multi-component wild set (6 non-trivial components of sizes `[7, 5, 4, 3, 3, 3]` + 7 isolated vertices, color counts `(4, 4, 4, 4, 3)`) on a non-canonical twisted 1-factorization of $Q_5$ with 3/10 Hamiltonian 32-cycle 2-factors and only 3 $C_4$ cycles (backed by 2,100+ diverse $Q_5$ 1-factorizations — including 6/10-Hamiltonian and 0-$C_4$ Kempe-extremal colorings — 100% admitting 19 edges, plus 20/20 Kempe-scrambled $Q_6$ 1-factorizations admitting 38 edges).
- **Exact Canonical Hypercube Wild Numbers on $Q_5$ and $Q_6$ (`hypercube_Q5_canonical_exact_nineteen`):** Multi-component forests strictly beat the single-tree even-core barrier on both $Q_5$ and $Q_6$, hitting the exact universal 1-factorization lower bound $2^{d-1} - 1 + \lceil (2^{d-1} - 1)/(d - 1) \rceil$:
  $$\mathrm{wld}_{\rho_{\mathrm{can}}}(Q_5) = \mathbf{19} \quad (\text{vs. even-core } 20), \qquad \mathrm{wld}_{\rho_{\mathrm{can}}}(Q_6) = \mathbf{38} \quad (\text{vs. even-core } 39).$$
- **Universal Even-Core Lower Bound & Exact Coding-Theoretic Witnesses (`hypercube_even_core_cover_le`):** Every connected odd-spanning even core $M \subseteq Q_d^{\mathrm{even}}$ ($d \ge 3$) satisfies
  $$|M| \;\ge\; \left\lceil \frac{2^{d-1} - 2}{d - 2} \right\rceil.$$
  This bound is achieved with **exact equality** in $Q_3$ ($|M_3| = 2$), $Q_4$ ($|M_4| = 3$), $Q_5$ ($|M_5| = 5$, $19 \le \mathrm{wld}_\rho(Q_5) \le 20$), $Q_6$ ($|M_6| = 8$, $38 \le \mathrm{wld}_\rho(Q_6) \le 39$), and **$Q_8$** ($|M_8| = 126/6 = \mathbf{21}$, constructed explicitly from the 16-word $[8, 4, 4]$ extended Hamming code augmented by 5 weight-2/4/6 connectors, yielding $146 \le \mathrm{wld}_\rho(Q_8) \le 148$ for EVERY 1-factorization of $Q_8$).
- **Universal Shifted-Fiber Extended Hamming Cores & Asymptotic Coloring-Independence of ALL Hypercubes $Q_d$ ($d \ge 4$) (`hypercube_universal_shifted_hamming_wild_set`, `hypercube_asymptotic_coloring_independence`):** For **every** integer dimension $d = 2^k + r \ge 4$ ($k \ge 2$, $0 \le r < 2^k$), taking the shifted-fiber even core $(\mathcal{H}_{2^k} \times Q_r^{\mathrm{even}}) \cup ((\mathcal{H}_{2^k} \oplus e_0) \times Q_r^{\mathrm{odd}})$ plus weight-4 midpoint connectors in the single $y = 0$ fiber constructs an explicit wild set $W \subseteq E(Q_d)$ of size $\le 2^{d-1} + 2^{d-1-k} + 2^{2^k-1-k} - 2$ connecting **every** color class of **every** 1-factorization $\rho$ of $Q_d$. Pairing this with `universal_proper_k_lower` proves universal asymptotic coloring-independence across the **entire hypercube family**:
  $$\frac{\max_\rho \mathrm{wld}_\rho(Q_d)}{\min_\rho \mathrm{wld}_\rho(Q_d)} \;<\; 1 + \frac{2}{d} \quad (\forall\, d \ge 4), \qquad \frac{\max_\rho \mathrm{wld}_\rho(Q_{2^k})}{\min_\rho \mathrm{wld}_\rho(Q_{2^k})} \;<\; 1 + \frac{1}{2^k} \quad (\forall\, k \ge 2),$$
  so $\mathrm{wld}_\rho(Q_d) = (1 + O(1/d))\,2^{d-1}$ for every 1-factorization $\rho$, contrasting sharply with the $3/2$ bipartite Class-1 rings $B_{r, 3t-1}$.

### 4. Sharp Asymptotic Coloring-Dependence Ratio $3/2$ on 2-Connected Bipartite Class-1 Graphs
- On the 2-connected bipartite $3t$-regular Class-1 ring $B_{r, 3t-1}$ ($|V| = (6t-2)r$, formed by joining $r$ copies of $K_{3t-1, 3t-1}$ via a ring of $r$ bridges):
  - **Starved 1-factorization (`bipartite_starve_lower_bound`):** Coloring all $r$ bridges with one color forces $\mathrm{wld}_{\rho_{\mathrm{starve}}}(B_{r, 3t-1}) \ge (6t - 2)r - 2$.
  - **Balanced $3 \times 3$ block-Latin-square 1-factorization (`blockWildEdges_card_le`, `blockWildEdges_connects_all_colors`):** Deleting one matched pair from $K_{3t, 3t}$ admits an explicit $4t$-edge local wild set per block (proved for ALL $t \ge 2$ via a 2-step chain for colors $C_0$ and a 4-step chain for $C_1, C_2$), yielding $\mathrm{wld}_{\rho_{\mathrm{bal}}}(B_{r, 3t-1}) \le (4t + 1)r - 1$.
  - **Ratio $3/2$ Limit (`bipartite_ratio_approaches_three_halves`):** For every rational $p/q < 3/2$, there exist $t, r \ge 2$ with $\mathrm{wld}_{\rho_{\mathrm{starve}}}(B_{r, 3t-1}) / \mathrm{wld}_{\rho_{\mathrm{bal}}}(B_{r, 3t-1}) > p/q$, approaching $3/2$ against the universal ceiling $< 2$.

### 5. Simple Cubic Class-1 Phenomenon & General $k$-Coloring NP-Completeness
- **2-Color Obstruction Vanishing on Simple Cubic Class-1 Graphs (`simple_cubic_two_color_strictly_below_lb`):** On every simple 3-regular 1-factorization $(M_1, M_2, M_3)$ on $2N$ vertices ($N \ge 2$), simplicity forces every cycle in $M_1 \cup A_3$ or $M_2 \cup B_3$ to use $\ge 2$ edges of $M_3$, so the exact Edmonds 2-color lower bound is strictly $< \lceil 3(N - 1)/2 \rceil$ (explaining why 4,800+ tested simple cubic Class-1 graphs — including Heawood, Möbius–Kantor, Pappus, Desargues, truncated polyhedra, and adversarial maximal-$C_4$ constructions — 100% hit $\lceil 3(N - 1)/2 \rceil$ exactly, in sharp contrast to cubic multigraphs).
- **Exact Set Cover Bijection / NP-Completeness (`set_cover_iff_wild_set`, `setCoverWildEdges_card`):** While $k = 2$ is polynomial-time solvable via Edmonds matroid intersection, deciding $\mathrm{wld}_\rho(G) \le t$ for general $k$-edge-colorings encodes arbitrary Set Cover instances bijectively and is therefore NP-complete.

---

## Verification Files

- [`BeyondComplete.lean`](BeyondComplete.lean) — Lean 4 / Mathlib (zero `sorry`, standard axioms only)
- [`GeneralWildTheory.lean`](GeneralWildTheory.lean) — Lean 4 / Mathlib (30 theorems, zero `sorry`, standard axioms only)
- [`check_beyond_complete.py`](check_beyond_complete.py) — Exact verification of $K_4 \square K_2$, Petersen, $G_{2k}$
- [`check_general_theory.py`](check_general_theory.py) — Exact zero-float verification of $Q_3 \dots Q_{10}$ (including the 21-vertex extended Hamming core for $Q_8$, universal shifted-fiber cores, $Q_5$ single-tree / 2-component barriers & twisted Hamiltonian 19-edge witness, and $d = 4..64$ ratio bounds), $B_{r, 3t-1}$ ($t \le 10$), and Set Cover bijection
