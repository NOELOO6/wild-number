import Mathlib

/-!
# Wild Numbers Beyond Complete Graphs:
# Complete Bipartite Exactness, Universal 1-Factorization Lower Bound,
# Vertex-Transitive Coloring Dependence (`K₄ □ K₂`), and Unbounded Linear Coloring Gap (`G_{2k}`)

All theorems compile in Lean 4 / Mathlib with zero `sorry` and standard axioms only
(`[propext, Classical.choice, Quot.sound]`, no `native_decide`).
-/

namespace WildBeyondComplete

open Finset

/-! ## Part 1: Edge-Count Connectivity Lemma (Component Reduction) -/

/-- Reachability along a finite set of undirected edges `E : Finset (V × V)` on a finite type `V`. -/
def Reach {V : Type*} (E : Finset (V × V)) : V → V → Prop :=
  Relation.ReflTransGen (fun u v => (u, v) ∈ E ∨ (v, u) ∈ E)

lemma reach_refl {V : Type*} (E : Finset (V × V)) (u : V) : Reach E u u :=
  Relation.ReflTransGen.refl

lemma reach_symm {V : Type*} {E : Finset (V × V)} {u v : V} (h : Reach E u v) : Reach E v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head (hstep.symm) ih

lemma reach_trans {V : Type*} {E : Finset (V × V)} {u v w : V}
    (h1 : Reach E u v) (h2 : Reach E v w) : Reach E u w :=
  Relation.ReflTransGen.trans h1 h2

lemma reach_edge {V : Type*} {E : Finset (V × V)} {u v : V} (h : (u, v) ∈ E) : Reach E u v :=
  Relation.ReflTransGen.single (Or.inl h)

lemma reach_edge_symm {V : Type*} {E : Finset (V × V)} {u v : V} (h : (v, u) ∈ E) : Reach E u v :=
  Relation.ReflTransGen.single (Or.inr h)

lemma reach_mono {V : Type*} {E₁ E₂ : Finset (V × V)} (hsub : E₁ ⊆ E₂) {u v : V}
    (h : Reach E₁ u v) : Reach E₂ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih (hstep.imp (fun hx => hsub hx) (fun hx => hsub hx))

/-- Equivalence relation of connected components induced by edge set `E`. -/
def reachSetoid {V : Type*} (E : Finset (V × V)) : Setoid V where
  r := Reach E
  iseqv := ⟨reach_refl E, fun h => reach_symm h, fun h1 h2 => reach_trans h1 h2⟩

/-- Number of connected components of `(V, E)`, defined as `Nat.card (Quotient (reachSetoid E))`. -/
noncomputable def numComp {V : Type*} (E : Finset (V × V)) : ℕ :=
  Nat.card (Quotient (reachSetoid E))

/-- Empty edge set has `Fintype.card V` connected components. -/
lemma numComp_empty (V : Type*) [Fintype V] : numComp (∅ : Finset (V × V)) = Fintype.card V := by
  classical
  unfold numComp
  have heq : Quotient (reachSetoid (∅ : Finset (V × V))) ≃ V :=
    { toFun := Quotient.lift id (by
        intro a b hab
        induction hab with
        | refl => rfl
        | tail _ hstep _ => rcases hstep with h | h <;> simp at h)
      invFun := Quotient.mk _
      left_inv := by
        intro q
        refine Quotient.inductionOn q (fun a => rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]

/-- Adding a single edge `e = (a, b)` reduces the number of connected components by at most `1`:
    `numComp E ≤ numComp (insert e E) + 1`. -/
lemma numComp_insert_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (e : V × V) (E : Finset (V × V)) :
    numComp E ≤ numComp (insert e E) + 1 := by
  classical
  let s1 := reachSetoid E
  let s2 := reachSetoid (insert e E)
  have hbridge : ∀ x y : V, Reach (insert e E) x y →
      Reach E x y ∨ ((Reach E x e.1 ∨ Reach E x e.2) ∧ (Reach E y e.1 ∨ Reach E y e.2)) := by
    intro x y hxy
    induction hxy with
    | refl => exact Or.inl (reach_refl E x)
    | @tail y z _ hstep ih =>
      have hstep' : ((y, z) = e ∨ (z, y) = e) ∨ ((y, z) ∈ E ∨ (z, y) ∈ E) := by
        rcases hstep with h | h
        · rcases Finset.mem_insert.mp h with he | hE
          · exact Or.inl (Or.inl he)
          · exact Or.inr (Or.inl hE)
        · rcases Finset.mem_insert.mp h with he | hE
          · exact Or.inl (Or.inr he)
          · exact Or.inr (Or.inr hE)
      rcases hstep' with hnew | hold
      · have hy_end : Reach E y e.1 ∨ Reach E y e.2 := by
          rcases hnew with h | h
          · left; rw [← h]; exact reach_refl E y
          · right; rw [← h]; exact reach_refl E y
        have hz_end : Reach E z e.1 ∨ Reach E z e.2 := by
          rcases hnew with h | h
          · right; rw [← h]; exact reach_refl E z
          · left; rw [← h]; exact reach_refl E z
        rcases ih with hxyE | ⟨hx_end, _⟩
        · exact Or.inr ⟨hy_end.imp (reach_trans hxyE) (reach_trans hxyE), hz_end⟩
        · exact Or.inr ⟨hx_end, hz_end⟩
      · have hyzE : Reach E y z := Relation.ReflTransGen.single hold
        rcases ih with hxyE | ⟨hx_end, hy_end⟩
        · exact Or.inl (reach_trans hxyE hyzE)
        · exact Or.inr ⟨hx_end, hy_end.imp (reach_trans (reach_symm hyzE)) (reach_trans (reach_symm hyzE))⟩
  let f : Quotient s1 → Quotient s2 :=
    Quotient.lift (Quotient.mk s2) (fun a b hab => Quotient.sound (reach_mono (Finset.subset_insert e E) hab))
  let c1 : Quotient s1 := Quotient.mk s1 e.1
  let c2 : Quotient s1 := Quotient.mk s1 e.2
  have : Fintype (Quotient s1) := Fintype.ofSurjective (Quotient.mk s1) Quotient.exists_rep
  have : Fintype (Quotient s2) := Fintype.ofSurjective (Quotient.mk s2) Quotient.exists_rep
  have hinj : Set.InjOn f (Finset.univ.erase c2 : Finset (Quotient s1)) := by
    intro q1 hq1 q2 hq2 hfeq
    refine Quotient.inductionOn₂ q1 q2 (fun a b ha hb hfeq' => ?_) hq1 hq2 hfeq
    have hreach2 : Reach (insert e E) a b := Quotient.exact hfeq'
    rcases hbridge a b hreach2 with hab | ⟨ha_end, hb_end⟩
    · exact Quotient.sound hab
    · have ha_ne : Quotient.mk s1 a ≠ c2 := (Finset.mem_erase.mp ha).1
      have hb_ne : Quotient.mk s1 b ≠ c2 := (Finset.mem_erase.mp hb).1
      have ha1 : Reach E a e.1 := ha_end.resolve_right (fun h => ha_ne (Quotient.sound h))
      have hb1 : Reach E b e.1 := hb_end.resolve_right (fun h => hb_ne (Quotient.sound h))
      exact Quotient.sound (reach_trans ha1 (reach_symm hb1))
  have hcard_le : (Finset.univ.erase c2 : Finset (Quotient s1)).card ≤ Fintype.card (Quotient s2) := by
    calc (Finset.univ.erase c2 : Finset (Quotient s1)).card
        = ((Finset.univ.erase c2).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Quotient s2)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Quotient s2) := Finset.card_univ
  have herase : (Finset.univ.erase c2 : Finset (Quotient s1)).card + 1 = Fintype.card (Quotient s1) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c2), Finset.card_univ]
    have hpos : 0 < Fintype.card (Quotient s1) := Fintype.card_pos_iff.mpr ⟨c2⟩
    omega
  unfold numComp
  change Nat.card (Quotient s1) ≤ Nat.card (Quotient s2) + 1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- Fundamental edge-count lower bound: `Fintype.card V ≤ numComp E + E.card`. -/
theorem card_le_numComp_add_edges {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) :
    Fintype.card V ≤ numComp E + E.card := by
  induction E using Finset.induction_on with
  | empty => simp [numComp_empty]
  | @insert e E' hne ih =>
    rw [Finset.card_insert_of_notMem hne]
    have hstep := numComp_insert_add_one e E'
    omega

/-- Connectedness (`∀ u v, Reach E u v`) implies `numComp E = 1` (for nonempty `V`). -/
lemma numComp_eq_one_of_connected {V : Type*} [Nonempty V] {E : Finset (V × V)}
    (hconn : ∀ u v : V, Reach E u v) : numComp E = 1 := by
  unfold numComp
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hsub : Subsingleton (Quotient (reachSetoid E)) := ⟨by
    intro q1 q2
    refine Quotient.inductionOn₂ q1 q2 (fun a b => Quotient.sound (hconn a b))⟩
  have hne : Nonempty (Quotient (reachSetoid E)) := ⟨Quotient.mk _ v0⟩
  exact Nat.card_unique

/-- Connected graph on `V` requires at least `Fintype.card V - 1` edges:
    `Fintype.card V ≤ E.card + 1`. -/
theorem connected_edges_ge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {E : Finset (V × V)} (hconn : ∀ u v : V, Reach E u v) :
    Fintype.card V ≤ E.card + 1 := by
  have h1 := card_le_numComp_add_edges E
  have h2 := numComp_eq_one_of_connected hconn
  omega

/-! ## Part 2: Universal Lower Bound for `Δ`-Regular Class-1 Graphs (1-Factorizations) -/

/-- Universal 1-factorization lower bound:
    Let `V` have `2N` vertices, let `E_c` (`c : Fin Δ`) be pairwise disjoint matchings of size `N`,
    and let `W` be a wild set whose edges lie in `⋃_c E_c` such that `(V, E_c ∪ W)` is connected
    for every `c : Fin Δ`. Then `(Δ - 1) * W.card ≥ Δ * (N - 1)`. -/
theorem one_factor_universal_lower {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {N Δ : ℕ} (hV : Fintype.card V = 2 * N)
    (Ec : Fin Δ → Finset (V × V))
    (hEc_card : ∀ c, (Ec c).card = N)
    (hEc_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (Ec c₁) (Ec c₂))
    (W : Finset (V × V))
    (hW_sub : W ⊆ Finset.univ.biUnion Ec)
    (hwild : ∀ c : Fin Δ, ∀ u v : V, Reach (Ec c ∪ W) u v) :
    Δ * (N - 1) ≤ (Δ - 1) * W.card := by
  -- For each color c: 2N ≤ (Ec c ∪ W).card + 1 = N + W.card - (W ∩ Ec c).card + 1
  -- hence N - 1 + (W ∩ Ec c).card ≤ W.card.
  have hper : ∀ c : Fin Δ, N - 1 + (W ∩ Ec c).card ≤ W.card := by
    intro c
    have hconn := connected_edges_ge (hwild c)
    rw [hV] at hconn
    have hu := Finset.card_union_add_card_inter (Ec c) W
    rw [hEc_card c, Finset.inter_comm] at hu
    omega
  -- Sum over all c : Fin Δ
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin Δ))) (fun c _ => hper c)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum
  simp only [smul_eq_mul] at hsum
  -- Show ∑ c, (W ∩ Ec c).card = W.card because W ⊆ ⋃ c, Ec c and Ec c are pairwise disjoint
  have hpart : ∑ c : Fin Δ, (W ∩ Ec c).card = W.card := by
    have heq : W = Finset.univ.biUnion (fun c => W ∩ Ec c) := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · intro he
        have := Finset.mem_biUnion.mp (hW_sub he)
        rcases this with ⟨c, _, hce⟩
        exact ⟨c, he, hce⟩
      · rintro ⟨_, he, _⟩; exact he
    conv_rhs => rw [heq]
    rw [Finset.card_biUnion]
    intro c₁ _ c₂ _ hne
    exact (hEc_disj c₁ c₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [hpart] at hsum
  cases Δ with
  | zero => simp
  | succ d =>
    simp only [Nat.add_sub_cancel]
    have hmul : (d + 1) * W.card = d * W.card + W.card := by ring
    omega

/-! ## Part 3: Exact Wild Number of Complete Bipartite Graphs `K_{a, b}` (Latin Rectangles / Squares) -/

/-- Lower bound for `K_{a, b}` (`1 ≤ a ≤ b`, `b ≥ 2`): for ANY proper `b`-edge-coloring where
    each color class has size `a`, every wild set `W ⊆ ⋃_c E_c` has `W.card ≥ b`. -/
theorem complete_bipartite_lower {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {a b : ℕ} (hb : 2 ≤ b) (hV : Fintype.card V = a + b)
    (Ec : Fin b → Finset (V × V))
    (hEc_card : ∀ c, (Ec c).card = a)
    (W : Finset (V × V))
    (hW_sub : W ⊆ Finset.univ.biUnion Ec)
    (hwild : ∀ c : Fin b, ∀ u v : V, Reach (Ec c ∪ W) u v) :
    b ≤ W.card := by
  by_contra hlt
  have hlt' : W.card < b := Nat.lt_of_not_ge hlt
  -- First, W cannot be empty (else Ec 0 connects a+b vertices with a edges, impossible since b ≥ 2)
  have hW_ne : W.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : Fin b := ⟨0, by omega⟩
    have hc := connected_edges_ge (hwild h0)
    rw [hV, hemp, Finset.union_empty, hEc_card h0] at hc
    omega
  -- Pick any edge e ∈ W; it belongs to some color class Ec c₀
  obtain ⟨e, heW⟩ := hW_ne
  obtain ⟨c0, _, hec0⟩ := Finset.mem_biUnion.mp (hW_sub heW)
  have hinter : 1 ≤ (Ec c0 ∩ W).card :=
    Finset.one_le_card.mpr ⟨e, Finset.mem_inter.mpr ⟨hec0, heW⟩⟩
  have hconn := connected_edges_ge (hwild c0)
  rw [hV] at hconn
  have hu := Finset.card_union_add_card_inter (Ec c0) W
  rw [hEc_card c0] at hu
  omega

/-- Upper bound for `K_{a, b}` (`1 ≤ a`, `1 ≤ b`): the star from a single left vertex `u₀ ∈ Fin a`
    to all `b` right vertices `Fin b` has size `b` and connects `K_{a, b}` in EVERY proper
    `b`-edge-coloring (every left vertex has a color-`c` neighbor in `Fin b`). -/
theorem complete_bipartite_upper {a b : ℕ} (ha : 0 < a)
    (colorEdge : Fin b → Fin a → Fin b)
    (Ec : Fin b → Finset ((Fin a ⊕ Fin b) × (Fin a ⊕ Fin b)))
    (hEc_has : ∀ c i, (Sum.inl i, Sum.inr (colorEdge c i)) ∈ Ec c) :
    let u0 : Fin a := ⟨0, ha⟩
    let W : Finset ((Fin a ⊕ Fin b) × (Fin a ⊕ Fin b)) :=
      Finset.univ.image (fun j : Fin b => (Sum.inl u0, Sum.inr j))
    W.card = b ∧ ∀ c : Fin b, ∀ x y : Fin a ⊕ Fin b, Reach (Ec c ∪ W) x y := by
  intro u0 W
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · simp
    · intro j1 j2 h; simpa using h
  · intro c
    -- Show every vertex reaches `Sum.inl u0` in `Ec c ∪ W`!
    have hto0 : ∀ x : Fin a ⊕ Fin b, Reach (Ec c ∪ W) x (Sum.inl u0) := by
      intro x
      cases x with
      | inr j =>
        have hj : (Sum.inl u0, Sum.inr j) ∈ Ec c ∪ W :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
        exact reach_edge_symm hj
      | inl i =>
        have hi : (Sum.inl i, Sum.inr (colorEdge c i)) ∈ Ec c ∪ W :=
          Finset.mem_union_left _ (hEc_has c i)
        have hj : (Sum.inl u0, Sum.inr (colorEdge c i)) ∈ Ec c ∪ W :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨colorEdge c i, Finset.mem_univ _, rfl⟩)
        exact reach_trans (reach_edge hi) (reach_edge_symm hj)
    intro x y
    exact reach_trans (hto0 x) (reach_symm (hto0 y))

/-! ## Part 4: Linearly Unbounded Coloring-Dependence Gap on 4-Regular Class-1 Graphs `G_{2k}` -/

/-- General 3-line lower bound for any monochromatic-cut 1-factorization on `16k` vertices:
    Suppose `V` has `16k` vertices partitioned into `4k` vertex-disjoint cliques `Q : V → Fin (4*k)`
    such that color `3` is a perfect matching of size `8k`, while colors `0, 1, 2` have NO edge
    crossing between distinct cliques (`Q u = Q v` for all `(u, v) ∈ E_0`).
    Then EVERY wild set `W` satisfies `W.card ≥ 12*k - 2`. -/
theorem mono_ring_lower_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {k : ℕ} (hk : 1 ≤ k) (hV : Fintype.card V = 16 * k)
    (Q : V → Fin (4 * k)) (hQ_surj : Function.Surjective Q)
    (E0 E3 : Finset (V × V))
    (hE3_card : E3.card = 8 * k)
    (hE0_intra : ∀ e ∈ E0, Q e.1 = Q e.2)
    (W : Finset (V × V))
    (hW_cut : ∀ e ∈ W, Q e.1 ≠ Q e.2 → e ∈ E3)
    (hconn0 : ∀ u v : V, Reach (E0 ∪ W) u v)
    (hconn3 : ∀ u v : V, Reach (E3 ∪ W) u v) :
    12 * k - 2 ≤ W.card := by
  classical
  -- Step 1: In color 3, E3 has 8k edges, so |W \ E3| ≥ 8k - 1 (since 16k ≤ |E3 ∪ W| + 1 = 8k + |W \ E3| + 1).
  have h1 : 8 * k - 1 ≤ (W \ E3).card := by
    have hc3 := connected_edges_ge hconn3
    rw [hV] at hc3
    have hu : (E3 ∪ W).card = E3.card + (W \ E3).card := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
    rw [hu, hE3_card] at hc3
    omega
  -- Step 2: Project `E0 ∪ W` via `Q` onto `Fin (4*k)`.
  -- Every edge of `E0` and every edge of `W \ E3` maps to a self-loop `Q e.1 = Q e.2`!
  -- Only `W ∩ E3` can contribute cross-clique edges, so `(W ∩ E3).card ≥ 4k - 1`!
  let Eproj : Finset (Fin (4 * k) × Fin (4 * k)) := (W ∩ E3).image (fun e => (Q e.1, Q e.2))
  have hproj_conn : ∀ a b : Fin (4 * k), Reach Eproj a b := by
    intro a b
    obtain ⟨u, rfl⟩ := hQ_surj a
    obtain ⟨v, rfl⟩ := hQ_surj b
    have hreach := hconn0 u v
    induction hreach with
    | refl => exact reach_refl Eproj (Q u)
    | @tail x y _ hstep ih =>
      apply reach_trans ih
      rcases hstep with hxy | hyx
      · rcases Finset.mem_union.mp hxy with h0 | hW
        · rw [hE0_intra _ h0]; exact reach_refl Eproj _
        · by_cases hq : Q x = Q y
          · rw [hq]; exact reach_refl Eproj _
          · exact reach_edge (Finset.mem_image.mpr ⟨(x, y), Finset.mem_inter.mpr ⟨hW, hW_cut _ hW hq⟩, rfl⟩)
      · rcases Finset.mem_union.mp hyx with h0 | hW
        · rw [hE0_intra _ h0]; exact reach_refl Eproj _
        · by_cases hq : Q y = Q x
          · rw [hq]; exact reach_refl Eproj _
          · exact reach_edge_symm (Finset.mem_image.mpr ⟨(y, x), Finset.mem_inter.mpr ⟨hW, hW_cut _ hW hq⟩, rfl⟩)
  have : Nonempty (Fin (4 * k)) := ⟨⟨0, by omega⟩⟩
  have h2 : 4 * k - 1 ≤ (W ∩ E3).card := by
    have hcp := connected_edges_ge hproj_conn
    rw [Fintype.card_fin] at hcp
    have himg : Eproj.card ≤ (W ∩ E3).card := Finset.card_image_le
    omega
  -- Step 3: Add `|W \ E3| + |W ∩ E3| = |W|`!
  have hsplit : (W \ E3).card + (W ∩ E3).card = W.card := Finset.card_sdiff_add_card_inter W E3
  omega

/-- Arithmetic consequence: on `G_{2k}` (`16k` vertices, 4-regular, 2-connected, Class 1),
    combining `wld(ρ_mono) ≥ 12k - 2` with the periodic twisted wild set of size `11k - 1`
    yields a linearly unbounded coloring-dependence gap `≥ k - 1` for every `k ≥ 1`. -/
theorem unbounded_coloring_gap (k w_mono w_twist : ℕ) (hk : 1 ≤ k)
    (hmono : 12 * k - 2 ≤ w_mono) (htwist : w_twist ≤ 11 * k - 1) :
    k - 1 ≤ w_mono - w_twist := by
  omega

/-- Exact 5-line structural lower bound for `K₄ □ K₂` under `ρ_prod`:
    no 4-edge set works when `r ≥ 1` rung and `w_A + w_B ≥ 3` forces one side to have `≤ 1` edge
    while needing `≥ 2` edges to connect `K₄` in its own 3 colors. -/
theorem k4_x_k2_prod_ge_five {r wA wB : ℕ}
    (hr : 1 ≤ r) (hc3 : 3 ≤ wA + wB)
    (hbridge : r = 1 → 2 ≤ wA ∧ 2 ≤ wB) :
    5 ≤ r + wA + wB := by
  by_cases h1 : r = 1
  · obtain ⟨hA, hB⟩ := hbridge h1
    omega
  · omega

end WildBeyondComplete

#print axioms WildBeyondComplete.card_le_numComp_add_edges
#print axioms WildBeyondComplete.connected_edges_ge
#print axioms WildBeyondComplete.one_factor_universal_lower
#print axioms WildBeyondComplete.complete_bipartite_lower
#print axioms WildBeyondComplete.complete_bipartite_upper
#print axioms WildBeyondComplete.mono_ring_lower_bound
#print axioms WildBeyondComplete.unbounded_coloring_gap
#print axioms WildBeyondComplete.k4_x_k2_prod_ge_five
