import SquareColorings

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace WildNumber.SquareColorings
open Finset WildExact WildNumber.ManySquares
noncomputable section

/-- The matching color on the edge xy fixes both endpoints. -/
private theorem edge_at_pair (g : G) {x y : V} (ne : x ≠ y) :
    edge g (g.paint x y) x = {x,y} := by
  have h := mate_spec g (g.paint x y) x
  have eq := g.proper _ _ _ h.1 ne h.2
  simp [edge,eq]

private theorem paint_of_same (g : G) (c : C) {x y : V} (ne : x ≠ y)
    (eq : edge g c x = edge g c y) : g.paint x y = c := by
  have mem : y ∈ edge g c x := eq ▸ in_edge g c y
  rcases mem_insert.mp mem with e|e
  · exact (ne e.symm).elim
  · rw [mem_singleton.mp e]
    exact (mate_spec g c x).2

private theorem two_edges (g : G) (c : C) {s : Finset V} (hs : s ∈ colorFours g c) :
    ∃ e ∈ edges g c, ∃ f ∈ edges g c, s=e∪f := by
  obtain ⟨v,_,h⟩ := mem_biUnion.mp hs
  obtain ⟨f,hf,rfl⟩ := mem_image.mp h
  exact ⟨_,edges_mem g c v,_,(mem_erase.mp hf).2,rfl⟩

private theorem triangle_color (g : G) (c : C) {x y z : V} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    {s : Finset V} (hs : s ∈ colorFours g c) (hx : x∈s) (hy : y∈s) (hz : z∈s) :
    g.paint x y=c ∨ g.paint x z=c ∨ g.paint y z=c := by
  obtain ⟨e,he,f,hf,rfl⟩ := two_edges g c hs
  have split (v : V) (hv : v ∈ e∪f) : edge g c v = e ∨ edge g c v = f :=
    (mem_union.mp hv).imp (owner g c he) (owner g c hf)
  have a := split x hx
  have b := split y hy
  have d := split z hz
  have left := paint_of_same g c xy
  have mid := paint_of_same g c xz
  have right := paint_of_same g c yz
  rcases a with a|a <;> rcases b with b|b <;> rcases d with d|d <;> solve
    | exact Or.inl (left (a.trans b.symm))
    | exact Or.inr (Or.inl (mid (a.trans d.symm)))
    | exact Or.inr (Or.inr (right (b.trans d.symm)))

def throughThree (g : G) (c : C) (x y z : V) : Sets :=
  (colorFours g c).filter (fun s => x∈s ∧ y∈s ∧ z∈s)

private theorem one_completion (g : G) {x y z : V} (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    (throughThree g (g.paint x y) x y z).card=1 := by
  let c := g.paint x y
  have e : edge g c x = {x,y} := edge_at_pair g xy
  have ze : z ∉ edge g c x := by simp [e,xz.symm,yz.symm]
  have diff : edge g c z ≠ edge g c x := fun h => ze (h ▸ in_edge g c z)
  have allowed := mem_erase.mpr ⟨diff,edges_mem g c z⟩
  apply card_eq_one.mpr
  refine ⟨edge g c x ∪ edge g c z, ?_⟩
  ext s
  constructor
  · intro h
    obtain ⟨hs,hx,_,hz⟩ := mem_filter.mp h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ((through_iff g c x).mpr ⟨hs,hx⟩)
    have own := owner g c (mem_erase.mp hf).2 ((mem_union.mp hz).resolve_left ze)
    simp [own]
  · intro h
    obtain rfl := mem_singleton.mp h
    have markedHere : edge g c x ∪ edge g c z ∈ marked g c x :=
      mem_image.mpr ⟨_,allowed,rfl⟩
    exact mem_filter.mpr ⟨((through_iff g c x).mp markedHere).1,mem_union_left _ (in_edge g c x),
      mem_union_left _ (by simp [e]),mem_union_right _ (in_edge g c z)⟩

/-- For a fixed color, three distinct points have exactly one completion
to a labeled four-set if the color occurs on their triangle. -/
theorem triangle_completions (g : G) (c : C) {x y z : V}
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    (throughThree g c x y z).card =
      if c ∈ ({g.paint x y,g.paint x z,g.paint y z} : Finset C) then 1 else 0 := by
  classical
  split_ifs with hc
  · simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl
    · exact one_completion g xy xz yz
    · have perm : throughThree g (g.paint x z) x y z = throughThree g (g.paint x z) x z y := by
        unfold throughThree
        apply filter_congr
        intro s _
        exact and_congr_right' and_comm
      rw [perm]
      exact one_completion g xz xy yz.symm
    · have perm : throughThree g (g.paint y z) x y z = throughThree g (g.paint y z) y z x := by
        unfold throughThree
        apply filter_congr
        intro s _
        exact ⟨fun a => ⟨a.2.1,a.2.2,a.1⟩,fun a => ⟨a.2.2,a.1,a.2.1⟩⟩
      rw [perm]
      exact one_completion g yz xy.symm xz.symm
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_not_mem.mpr
    intro s hs
    obtain ⟨hs,hx,hy,hz⟩ := mem_filter.mp hs
    have t := triangle_color g c xy xz yz hs hx hy hz
    simp only [mem_insert,mem_singleton] at hc
    exact hc (t.imp Eq.symm (Or.imp Eq.symm Eq.symm))

/-- The distinct rooted triples through an ordinary pair carry three
color labels in total, including multiplicities. -/
theorem three_labels_through_triangle (g : G) {x y z : V} (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    (∑ c : C, (throughThree g c x y z).card) = 3 := by
  classical
  have a : g.paint x y ≠ g.paint x z := fun h => yz (g.proper _ _ _ xy xz h)
  have b : g.paint x y ≠ g.paint y z := fun h =>
    xz (g.proper _ _ _ xy.symm yz ((g.symm y x).trans h))
  have d : g.paint x z ≠ g.paint y z := fun h =>
    xy (g.proper _ _ _ xz.symm yz.symm ((g.symm z x).trans (h.trans (g.symm y z))))
  simp_rw [triangle_completions g _ xy xz yz]
  rw [Finset.sum_ite_mem]
  simp [a,b,d]

/-- Four-sets containing the fixed root and both points of an ordinary pair. -/
def cofaces (g : G) (r : V) (p : Finset V) : Sets :=
  (blocks g).filter (fun s => r ∈ s ∧ p ⊆ s)

theorem coface_load (g : G) {r x y : V} (rx : r ≠ x) (ry : r ≠ y) (xy : x ≠ y) :
    ∑ s ∈ cofaces g r {x,y}, labels g s = 3 := by
  classical
  let inside := cofaces g r {x,y}
  have byColor (c : C) : inside.filter (fun s => c ∈ colors g s) = throughThree g c r x y := by
    ext s
    simp only [inside,cofaces,throughThree,colors,mem_filter,mem_univ,true_and]
    have registered (hs : s ∈ colorFours g c) : s ∈ blocks g :=
      mem_biUnion.mpr ⟨c,mem_univ _,hs⟩
    simp only [insert_subset_iff,singleton_subset_iff]
    constructor
    · rintro ⟨⟨_,hr,hx,hy⟩,hc⟩
      exact ⟨hc,hr,hx,hy⟩
    · rintro ⟨hc,hr,hx,hy⟩
      exact ⟨⟨registered hc,hr,hx,hy⟩,hc⟩
  calc
    ∑ s ∈ inside, labels g s = ∑ s ∈ inside, ∑ c : C, if c ∈ colors g s then 1 else 0 := by
      apply sum_congr rfl
      intro s _
      rw [sum_ite_mem]
      simp [labels]
    _ = ∑ c : C, ∑ s ∈ inside, if c ∈ colors g s then 1 else 0 := sum_comm
    _ = ∑ c : C, (throughThree g c r x y).card := by
      apply sum_congr rfl
      intro c _
      rw [← byColor c,card_filter]
    _ = 3 := three_labels_through_triangle g rx ry xy

def weight (v : Nat) : Nat := if v=2 then 2 else if v=3 then 3 else 0

private theorem local_pairs (a : Sets) (f : Finset V → Nat)
    (label : ∀ s ∈ a, f s = 1 ∨ f s = 2 ∨ f s = 3)
    (load : ∑ s ∈ a, f s = 3) :
    a.card.choose 2 + ∑ s ∈ a, weight (f s) = 3 := by
  classical
  let n₂ := (a.filter (fun s => f s = 2)).card
  let n₃ := (a.filter (fun s => f s = 3)).card
  have e : a.card + n₂ + 2*n₃ = 3 := by
    rw [← load]
    simp only [n₂,n₃,card_filter,mul_sum]
    have ones : a.card = ∑ _ ∈ a, (1:Nat) := by simp
    rw [ones]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    rcases label s hs with h|h|h <;> simp [h]
  have dis : n₂ + n₃ ≤ a.card := by
    calc
      n₂ + n₃ = ∑ s ∈ a, ((if f s = 2 then 1 else 0)+(if f s = 3 then 1 else 0)) := by
        simp only [n₂,n₃,card_filter,sum_add_distrib]
      _ ≤ ∑ _ ∈ a, 1 := by
        apply sum_le_sum
        intro s hs
        rcases label s hs with h|h|h <;> simp [h]
      _ = a.card := by simp
  have prices : (∑ s ∈ a, weight (f s)) = 2*n₂+3*n₃ := by
    simp only [n₂,n₃,card_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    rcases label s hs with h|h|h <;> simp [h,weight]
  rw [prices]
  have cases : a.card=1 ∨ a.card=2 ∨ a.card=3 := by omega
  rcases cases with h|h|h <;> rw [h] <;> norm_num <;> omega

theorem coface_pair_identity (g : G) {r x y : V} (rx : r≠x) (ry : r≠y) (xy : x≠y) :
    (cofaces g r {x,y}).card.choose 2 + ∑ s ∈ cofaces g r {x,y}, weight (labels g s) = 3 := by
  apply local_pairs _ _ _ (coface_load g rx ry xy)
  intro s hs
  have := multiplicity g s (mem_filter.mp hs).1
  omega

/-- All unordered pairs away from the deleted vertex. -/
def ordinaryPairs (r : V) : Sets := (univ.erase r).powersetCard 2

private theorem ordinary_pair_count (r : V) : (ordinaryPairs r).card = 1275 := by
  simp [ordinaryPairs, card_erase_of_mem]
  decide

private theorem local_for_pair (g : G) (r : V) {p : Finset V} (hp : p ∈ ordinaryPairs r) :
    (cofaces g r p).card.choose 2 + ∑ s ∈ cofaces g r p, weight (labels g s) = 3 := by
  obtain ⟨inside,sz⟩ := mem_powersetCard.mp hp
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp sz
  have rx : r ≠ x := (mem_erase.mp (inside (by simp : x ∈ ({x,y} : Finset V)))).1.symm
  have ry : r ≠ y := (mem_erase.mp (inside (by simp : y ∈ ({x,y} : Finset V)))).1.symm
  exact coface_pair_identity g rx ry xy

private theorem three_pairs (r : V) (s : Finset V) :
    ((ordinaryPairs r).filter (fun p => p ⊆ s)) = (s.erase r).powersetCard 2 := by
  ext p
  simp only [ordinaryPairs,mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨outside,two⟩,inside⟩
    exact ⟨fun x hx => mem_erase.mpr ⟨(mem_erase.mp (outside hx)).1,inside hx⟩,two⟩
  · rintro ⟨sub,two⟩
    exact ⟨⟨fun x hx => mem_erase.mpr ⟨(mem_erase.mp (sub hx)).1,mem_univ _⟩,two⟩,
      fun x hx => (mem_erase.mp (sub hx)).2⟩

/-- The intrinsic shared-pair moment is exact for every K52 coloring and
every deletion. The correction is six per doubly labeled rooted triple
and nine per triply labeled rooted triple. -/
theorem intrinsic_pair_moment (g : G) (r : V) :
    (∑ p ∈ ordinaryPairs r, (cofaces g r p).card.choose 2) +
      3 * atVertex (blocks g) (fun s => weight (labels g s)) r = 3825 := by
  classical
  let cost (s : Finset V) := weight (labels g s)
  have swap (p : Finset V) :
      (∑ s ∈ cofaces g r p, cost s) =
        ∑ s ∈ blocks g, if r∈s ∧ p⊆s then cost s else 0 := by
    simp [cofaces,sum_filter]
  have total (s : Finset V) (hs : s ∈ blocks g) :
      (∑ p ∈ ordinaryPairs r, if r∈s ∧ p⊆s then cost s else 0) =
        3*(if r∈s then cost s else 0) := by
    by_cases inside : r∈s
    · simp only [inside,true_and,if_true]
      rw [← sum_filter, sum_const, three_pairs, card_powersetCard, card_erase_of_mem inside, four g s hs]
      rfl
    · simp [inside]
  have count :
      (∑ p ∈ ordinaryPairs r, ∑ s ∈ cofaces g r p, cost s) =
        3 * atVertex (blocks g) cost r := by
    simp_rw [swap]
    rw [sum_comm, atVertex, mul_sum]
    exact sum_congr rfl total
  change (∑ p ∈ ordinaryPairs r, (cofaces g r p).card.choose 2) +
      3 * atVertex (blocks g) cost r = 3825
  rw [← count, ← sum_add_distrib]
  calc
    _ = ∑ _ ∈ ordinaryPairs r, (3:Nat) := sum_congr rfl fun p hp => local_for_pair g r hp
    _ = 3825 := by simp [ordinary_pair_count]

#print axioms intrinsic_pair_moment

#print axioms coface_pair_identity
#print axioms three_labels_through_triangle
end
end WildNumber.SquareColorings
