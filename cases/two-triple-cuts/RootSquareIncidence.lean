import SquareColorings

set_option maxRecDepth 16384
namespace WildNumber.SquareColorings
open Finset WildExact WildNumber.ManySquares
noncomputable section

/-- Two distinct colors commute at the root precisely when their alternating
component through that root is a four-cycle. -/
abbrev rootCommutes (g : G) (c d : C) (r : V) : Prop :=
  mate g c (mate g d r) = mate g d (mate g c r)

private theorem other_mate (g : G) {c d : C} (ne : c ≠ d) (r : V) :
    mate g c r ≠ mate g d r := by
  intro h
  exact ne ((mate_spec g c r).2.symm.trans ((congrArg (g.paint r) h).trans (mate_spec g d r).2))

private theorem other_outside (g : G) {c d : C} (ne : c ≠ d) (r : V) :
    mate g d r ∉ edge g c r := by
  simp [edge, (mate_spec g d r).1.symm, (other_mate g ne r).symm]

private theorem square_candidate (g : G) {c d : C} (ne : c ≠ d) (r : V) :
    edge g c r ∪ edge g c (mate g d r) ∈ marked g c r := by
  apply mem_image.mpr
  refine ⟨edge g c (mate g d r),mem_erase.mpr ⟨?_,edges_mem _ _ _⟩,rfl⟩
  intro h
  exact other_outside g ne r (h ▸ in_edge g c (mate g d r))

private theorem square_forced (g : G) {c d : C} (ne : c ≠ d) {r : V} {s : Finset V}
    (hc : s ∈ marked g c r) (hd : s ∈ marked g d r) :
    s = edge g c r ∪ edge g c (mate g d r) := by
  have inside : mate g d r ∈ s := by
    obtain ⟨f,_,rfl⟩ := mem_image.mp hd
    exact mem_union_left _ (by simp [edge])
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hc
  have own := owner g c (mem_erase.mp hf).2 ((mem_union.mp inside).resolve_left (other_outside g ne r))
  rw [own]

theorem common_root_square (g : G) {c d : C} (ne : c ≠ d) (r : V) :
    (∃ s, s ∈ marked g c r ∧ s ∈ marked g d r) ↔ rootCommutes g c d r := by
  constructor
  · rintro ⟨s,hc,hd⟩
    have a := square_forced g ne hc hd
    have b := square_forced g ne.symm hd hc
    let last := mate g c (mate g d r)
    have inside : last ∈ edge g d r ∪ edge g d (mate g c r) := by
      rw [← b,a]
      exact mem_union_right _ (by simp [edge,last])
    have nr : last ≠ r := by
      intro h
      have eq := congrArg (mate g c) h
      rw [show mate g c last = mate g d r from mate_involutive g c _] at eq
      exact other_mate g ne r eq.symm
    have nd : last ≠ mate g d r := (mate_spec g c (mate g d r)).1.symm
    have nc : last ≠ mate g c r := fun h =>
      (mate_spec g d r).1.symm ((mate_involutive g c).injective h)
    simpa [edge,nr,nd,nc] using inside
  · intro h
    refine ⟨_,square_candidate g ne r,?_⟩
    have eq : edge g c r ∪ edge g c (mate g d r) = edge g d r ∪ edge g d (mate g c r) := by
      ext v
      simp [edge,show mate g c (mate g d r) = mate g d (mate g c r) from h,or_assoc,or_comm,or_left_comm]
    rw [eq]
    exact square_candidate g ne.symm r

/-- Each commuting pair through the root contributes exactly one marked
four-set. All other pairs have none. -/
theorem common_root_square_card (g : G) {c d : C} (ne : c ≠ d) (r : V) :
    ((marked g c r) ∩ (marked g d r)).card = if rootCommutes g c d r then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨s,hc,hd⟩ := (common_root_square g ne r).mpr h
    apply card_eq_one.mpr
    refine ⟨s,?_⟩
    ext t
    constructor
    · intro ht
      obtain ⟨cc,dd⟩ := mem_inter.mp ht
      exact mem_singleton.mpr ((square_forced g ne cc dd).trans (square_forced g ne hc hd).symm)
    · intro ht
      obtain rfl := mem_singleton.mp ht
      exact mem_inter.mpr ⟨hc,hd⟩
  · rw [card_eq_zero,eq_empty_iff_forall_not_mem]
    intro s hs
    exact h ((common_root_square g ne r).mp ⟨s,mem_inter.mp hs⟩)

/-- Indicator expressed without choosing an ordering of an unordered pair. -/
noncomputable def pairSquare (g : G) (r : V) (p : Finset C) : Prop :=
  ∃ s ∈ blocks g, r∈s ∧ p ⊆ colors g s

open scoped Classical in
theorem root_square_count (g : G) (r : V) :
    atVertex (blocks g) (fun s => (labels g s).choose 2) r =
      (((univ : Finset C).powersetCard 2).filter (pairSquare g r)).card := by
  classical
  let pairs := (univ : Finset C).powersetCard 2
  let marks (p : Finset C) := (blocks g).filter (fun s => r∈s ∧ p ⊆ colors g s)
  have localCount (p : Finset C) (hp : p ∈ pairs) :
      (marks p).card = if pairSquare g r p then 1 else 0 := by
    obtain ⟨c,d,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
    have sets : marks {c,d} = marked g c r ∩ marked g d r := by
      ext s
      simp only [marks,mem_filter,mem_inter,insert_subset_iff,singleton_subset_iff,
        colors,mem_univ,true_and,through_iff]
      constructor
      · rintro ⟨_,hr,hc,hd⟩
        exact ⟨⟨hc,hr⟩,hd,hr⟩
      · rintro ⟨⟨hc,hr⟩,hd,_⟩
        exact ⟨mem_biUnion.mpr ⟨c,mem_univ _,hc⟩,hr,hc,hd⟩
    have iff : pairSquare g r {c,d} ↔ rootCommutes g c d r := by
      rw [← common_root_square g ne r]
      change (∃ s ∈ blocks g, r∈s ∧ ({c,d}:Finset C) ⊆ colors g s) ↔ _
      constructor
      · rintro ⟨s,hs,hr,hp⟩
        have h : s∈marks {c,d} := mem_filter.mpr ⟨hs,hr,hp⟩
        exact ⟨s,mem_inter.mp (sets ▸ h)⟩
      · rintro ⟨s,hc,hd⟩
        have h : s ∈ marks {c,d} := sets.symm ▸ mem_inter.mpr ⟨hc,hd⟩
        exact ⟨s,mem_filter.mp h⟩
    rw [sets, common_root_square_card g ne r, iff]
    split_ifs <;> rfl
  have countAt (s : Finset V) :
      (if r∈s then (labels g s).choose 2 else 0) =
        ∑ p ∈ pairs, if r∈s ∧ p ⊆ colors g s then 1 else 0 := by
    by_cases hr : r∈s
    · have which : pairs.filter (fun p => p ⊆ colors g s) = (colors g s).powersetCard 2 := by
        ext p
        simp [pairs,mem_powersetCard,and_comm]
      simp only [hr,if_true,true_and]
      rw [← card_filter,which,card_powersetCard]
      rfl
    · simp [hr]
  calc
    _ = ∑ s ∈ blocks g, ∑ p ∈ pairs, if r∈s ∧ p ⊆ colors g s then 1 else 0 :=
      sum_congr rfl fun s _ => countAt s
    _ = ∑ p ∈ pairs, ∑ s ∈ blocks g, if r∈s ∧ p ⊆ colors g s then 1 else 0 := sum_comm
    _ = ∑ p ∈ pairs, if pairSquare g r p then 1 else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [← card_filter]
      exact localCount p hp
    _ = _ := by rw [card_filter]

open scoped Classical in
/-- Exact root-square frequency used in the two-color support bound. -/
theorem root_square_frequency (g : G) (r : V) :
    (((univ : Finset C).powersetCard 2).filter (pairSquare g r)).card +
      atVertex (blocks g) (fun _ => 1) r =
      1275 + atVertex (blocks g) (fun s => if labels g s = 3 then 1 else 0) r := by
  classical
  rw [← root_square_count, ← total_labels g r]
  unfold atVertex
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  by_cases hr : r∈s
  · have labelsRange := multiplicity g s hs
    have h : labels g s = 1 ∨ labels g s = 2 ∨ labels g s = 3 := by omega
    rcases h with h|h|h <;> simp [hr,h]
  · simp [hr]

abbrev rootSquares (g : G) (r : V) :=
  atVertex (blocks g) (fun s => (labels g s).choose 2) r

theorem minimum_square_root (g : G) :
    ∃ r, 13 * rootSquares g r ≤ squareCount g := by
  classical
  obtain ⟨r,_,best⟩ := (univ : Finset V).exists_min_image (rootSquares g) univ_nonempty
  refine ⟨r,?_⟩
  have all := sum_le_sum (s := (univ : Finset V)) (fun x hx => best x hx)
  have count := count_four_times (blocks g) (four g) (fun s => (labels g s).choose 2)
  change (∑ x : V, rootSquares g x) = 4 * squareCount g at count
  rw [count] at all
  simp at all
  omega

theorem root_triple_charge (g : G) (r : V) :
    3 * atVertex (blocks g) (fun s => if labels g s=3 then 1 else 0) r ≤ rootSquares g r := by
  unfold rootSquares atVertex
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  by_cases hr : r∈s
  · have bound := multiplicity g s hs
    have t : labels g s=1 ∨ labels g s=2 ∨ labels g s=3 := by omega
    rcases t with h|h|h <;> simp [hr,h]
  · simp [hr]

/-- If a K52 coloring has at most 25 alternating squares, it has a deletion
free of root squares or a deletion with exactly one repeated rooted triple.
In the second case at least thirteen squares occur globally. -/
theorem minimum_root_25 (g : G) (budget : squareCount g ≤ 25) :
    ∃ r, (rootSquares g r = 0 ∧ atVertex (blocks g) (fun _ => 1) r = 1275) ∨
      (rootSquares g r = 1 ∧ 13 ≤ squareCount g ∧ atVertex (blocks g) (fun _ => 1) r = 1274) := by
  classical
  obtain ⟨r,hr⟩ := minimum_square_root g
  refine ⟨r,?_⟩
  have freq := root_square_frequency g r
  rw [← root_square_count] at freq
  change rootSquares g r + _ = _ at freq
  have triple := root_triple_charge g r
  omega

/-- A minimum-density deletion prices the total number of alternating squares
in terms of its own observed rooted families. The conclusion holds without
a hypothesis on the color pair spectra. -/
theorem select_minimum_density (g : G) :
    ∃ r, let m := atVertex (blocks g) (fun _ => 1) r
         (∀ v, m ≤ atVertex (blocks g) (fun _ => 1) v) ∧
           squareCount g ≤ 13*(3*(1275-m)/2) ∧
           1275-m ≤ rootSquares g r ∧ 2*rootSquares g r ≤ 3*(1275-m) := by
  classical
  let size := atVertex (blocks g) (fun _ => 1)
  obtain ⟨r,_,best⟩ := (univ : Finset V).exists_min_image size univ_nonempty
  have minimal (v : V) : size r ≤ size v := best v (mem_univ _)
  have globalCap := square_cap_at_minimum (blocks g) (four g) (labels g) (multiplicity g)
    (total_labels g) (size r) minimal
  change 4*squareCount g ≤ 52*(3*(1275-size r)/2) at globalCap
  have freq := root_square_frequency g r
  rw [← root_square_count] at freq
  change rootSquares g r + size r = _ at freq
  have triple := root_triple_charge g r
  have cap := rooted_excess_identity (blocks g) (labels g)
    (fun s hs => (multiplicity g s hs).1) r
  rw [total_labels] at cap
  change size r + _ = 1275 at cap
  refine ⟨r,minimal,?_,?_,?_⟩ <;> dsimp only [size] at * <;> omega

#print axioms select_minimum_density

#print axioms minimum_root_25

#print axioms root_square_frequency

#print axioms common_root_square_card
end
end WildNumber.SquareColorings
