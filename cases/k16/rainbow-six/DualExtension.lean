import PartnerCounts
import HighColorSix

namespace WildPartners
open Finset WildSieve WildRootedFive

variable {V C : Type} [LinearOrder V]

theorem mem_partners (F : Factor V C) (B : Finset V) (c : C) {x : V} (outside : x ∉ B) :
    x ∈ partners F B c ↔ F.f c x ∈ B := by
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩ := mem_image.mp (mem_sdiff.mp h).1
    simpa only [← eq,F.invol c y] using hy
  · intro h
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨F.f c x,h,F.invol c x⟩,outside⟩

/-- An exterior star supplies all missing colors and avoids all doubled
colors exactly when every color occurs once or twice on its extension. -/
theorem fills_base_iff (F : Factor V C) (B : Finset V) {x : V} (outside : x ∉ B)
    (cap : ∀ c, Inside F c B ≤ 2) :
    (∀ c, 0 < Inside F c (insert x B) ∧ Inside F c (insert x B) ≤ 2) ↔
    (∀ c, Inside F c B = 0 → x ∈ partners F B c) ∧
    (∀ c, Inside F c B = 2 → x ∉ partners F B c) := by
  simp_rw [mem_partners F B _ outside,inside_insert F _ B outside]
  constructor
  · intro h
    constructor
    · intro c empty
      have z := (h c).1
      by_contra missing
      simp [empty,missing] at z
    · intro c doubled hits
      have z := (h c).2
      simp [doubled,hits] at z
  · rintro ⟨missing,doubled⟩ c
    have := cap c
    by_cases hit : F.f c x ∈ B
    · have small : Inside F c B ≠ 2 := fun z => doubled c z hit
      simp only [if_pos hit]
      omega
    · have pos : Inside F c B ≠ 0 := fun z => hit (missing c z)
      simp only [if_neg hit,Nat.add_zero]
      omega

/-- On a seven-set with no tripled color in a fifteen-factor coloring, six
doubled colors means every color occurs. This permits recognizing a dual
partner from the six pairs of repeated edges alone. -/
theorem six_doubles_iff (F : Factor V (Fin 15)) (S : Finset V) (size : S.card=7)
    (cap : ∀ c, Inside F c S ≤ 2) :
    (univ.filter (fun c => Inside F c S = 2)).card=6 ↔ ∀ c, 0 < Inside F c S := by
  classical
  have total := sum_inside F S
  rw [size,show Nat.choose 7 2=21 by decide] at total
  have split (c) : Inside F c S = (if 0 < Inside F c S then 1 else 0) +
      (if Inside F c S=2 then 1 else 0) := by
    have := cap c
    split <;> split <;> omega
  conv_lhs at total => arg 2; ext c; rw [split c]
  rw [sum_add_distrib,← card_filter,← card_filter] at total
  constructor
  · intro six c
    have full : (univ.filter (fun c => 0 < Inside F c S)).card=Fintype.card (Fin 15) := by
      rw [Fintype.card_fin]
      omega
    have un := eq_univ_of_card _ full
    have hc : c ∈ univ.filter (fun c => 0 < Inside F c S) := un.symm ▸ mem_univ c
    exact (mem_filter.mp hc).2
  · intro h
    have un : univ.filter (fun c => 0 < Inside F c S) = univ := by simp [h]
    rw [un,card_univ,Fintype.card_fin] at total
    omega

#print axioms fills_base_iff
#print axioms six_doubles_iff
end WildPartners
