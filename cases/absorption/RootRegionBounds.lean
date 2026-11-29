import RootLabelRegions

namespace WildSieve.RootLabelRegions
open Finset
variable {V C : Type} [LinearOrder V] [Fintype V] [Fintype C]

omit [Fintype V] in
theorem label_cap (F : Factor V C) (r : V) (U : Finset V) (ru : r∉U) :
    labels F r U≤U.card.choose 2 := by
  rw [label_formula F r U ru,←sum_inside F U]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)

omit [Fintype V] in
theorem label_zero (F : Factor V C) (r : V) (U : Finset V) (small : U.card<3) : labels F r U=0 := by
  have em : sides F {r} U 3=∅ := eq_empty_iff_forall_not_mem.mpr (fun T h => by
    obtain ⟨_,hc⟩ := side_mem.mp h
    have le := card_le_card (candidate_mem.mp hc).1
    rw [(candidate_mem.mp hc).2.1] at le
    omega)
  rw [sum_copies,em,sum_empty]

def labelLow (N u : Nat) := u*u-u*(N/2)
def labelHigh (N u : Nat) := u*u+(N-1-u).choose 2-u*(N/2)

theorem label_interval (F : Factor V C) (r : V) (U : Finset V) (ru : r∉U) (N : Nat)
    (sz : Fintype.card V=N) (even : 2*(N/2)=N) :
    labelLow N U.card ≤ labels F r U ∧ labels F r U ≤ labelHigh N U.card ∧
    (N-1-U.card<3 → labels F r U=labelHigh N U.card) := by
  let R := Uᶜ.erase r
  have rc : R.card=N-1-U.card := by
    rw [card_erase_of_mem (mem_compl.mpr ru),card_compl,sz]; omega
  have eq := complement_count F r U ru R rfl
  have le := label_cap F r R (not_mem_erase _ _)
  have product : U.card*N=2*(U.card*(N/2)) := by
    calc
      _ = U.card*(2*(N/2)) := congrArg (U.card*·) even.symm
      _ = _ := Nat.mul_left_comm ..
  rw [sz,product,rc] at eq
  rw [rc] at le
  unfold labelLow labelHigh
  refine ⟨by omega,by omega,?_⟩
  intro small
  have z := label_zero F r R (rc ▸ small)
  omega

/-- Bounds on the number of distinct rooted triples inside a region after
    the complete family has been restricted to a fixed free set. -/
def regionCap (N W m u : Nat) : Nat × Nat :=
  let lo := labelLow N u
  let hi := min W (min (u.choose 2) (labelHigh N u))
  (max ((lo+2)/3) (lo-(W-m)), min (u.choose 3) (min hi (m-((W-hi+2)/3))))

theorem regional_count (F : Factor V C) (r : V) (Q U : Finset V) (rq : r∉Q) (uq : U⊆Q)
    (N : Nat) (sz : Fintype.card V=N) (even : 2*(N/2)=N) :
    let W := labels F r Q
    let m := (sides F {r} Q 3).card
    let cap := regionCap N W m U.card
    cap.1≤(sides F {r} U 3).card ∧ (sides F {r} U 3).card≤cap.2 := by
  classical
  let A := sides F {r} Q 3
  let B := sides F {r} U 3
  have ru : r∉U := fun h => rq (uq h)
  obtain ⟨ll,lh,_⟩ := label_interval F r U ru N sz even
  have lc := label_cap F r U ru
  obtain ⟨low,high⟩ := distinct_loss F r Q U rq uq
  have mass (T) (h : T∈B) := copies_range F r U ru T h
  have loB := sum_le_sum (fun T h => (mass T h).1)
  have hiB := sum_le_sum (fun T h => (mass T h).2)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at loB hiB
  change B.card≤∑ T∈sides F {r} U 3,copies F r T at loB
  change (∑ T∈sides F {r} U 3,copies F r T)≤B.card*3 at hiB
  rw [←sum_copies] at loB hiB
  have cards : B.card≤A.card := by
    apply card_le_card
    intro T ht
    obtain ⟨c,hc⟩ := side_mem.mp ht
    obtain ⟨tu,rest⟩ := candidate_mem.mp hc
    exact side_mem.mpr ⟨c,candidate_mem.mpr ⟨tu.trans uq,rest⟩⟩
  have tripleBound : B.card≤U.card.choose 3 := by
    rw [←card_powersetCard]
    apply card_le_card
    intro T ht
    obtain ⟨_,hc⟩ := side_mem.mp ht
    exact mem_powersetCard.mpr ⟨(candidate_mem.mp hc).1,(candidate_mem.mp hc).2.1⟩
  change labels F r U+(A.card-B.card)≤labels F r Q at low
  change labels F r Q≤labels F r U+3*(A.card-B.card) at high
  change (regionCap N (labels F r Q) A.card U.card).1≤B.card ∧ B.card≤(regionCap N (labels F r Q) A.card U.card).2
  simp only [regionCap,max_le_iff,le_min_iff]
  omega

end WildSieve.RootLabelRegions
