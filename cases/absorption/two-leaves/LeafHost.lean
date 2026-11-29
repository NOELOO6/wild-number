import LeafSieve

namespace WildSieve.LeafSieve
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def levels (t : Nat) := (range t).filter fun j => 2≤j
def small (t j : Nat) := min j (t-j)
def shortSide (t j : Nat) (X : Finset V) := if 2*j≤t then X else Xᶜ

theorem short_size (t j : Nat) (order : Fintype.card V=3*t) (X : Finset V) (size : X.card=3*j) :
    (shortSide t j X).card=3*small t j := by
  unfold shortSide small
  split_ifs with le
  · rw [min_eq_left (by omega)]; exact size
  · rw [min_eq_right (by omega),card_compl,order,size]
    omega

theorem short_event (t j : Nat) (X : Finset V) : sealEvent (shortSide t j X)=sealEvent X := by
  unfold shortSide
  split_ifs
  · rfl
  · exact (seal_complement X).symm

theorem common_host (t : Nat) (ht : 0<t) (order : Fintype.card V=3*t)
    (bad : Nat → Finset (Finset V))
    (size : ∀ j,∀ X∈bad j,X.card=3*j)
    (degree : Nat → Nat) (count : Nat → Nat)
    (localBound : ∀ U z,z∈U → (active (bad 1) U z).card≤degree U.card)
    (globalBound : ∀ j∈levels t,(bad j).card≤count j)
    (h : Nat → ℚ) (positive : ∀ u≤3*t,0<h u)
    (budget : ∀ u,0<u → u≤3*t → (degree u : ℚ)*(sealWeight t 1*h (u-3))≤h (u-1)-h u)
    (tail : (∑ j∈levels t,(count j : ℚ)*(sealWeight t (small t j)*h (3*t-3*small t j)))<2*h (3*t)) :
    ∃ (L : Layout (univ : Finset V)) (p : V),∀ j,0<j → j<t →
      ∀ X∈bad j,L∈sealEvent X → p∈X := by
  classical
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  letI : Nonempty (Layout (univ : Finset V)) :=
    Fintype.card_pos_iff.mp ((card_layout _ _ (by simpa using order)).symm ▸ ways_pos t)
  let J : Finset Nat := {1}
  let s := @scope V J bad
  let K := levels t
  let r (i : Events K bad) := shortSide t i.1.val i.2.val
  let e (i : Events K bad) := sealEvent i.2.val
  have nn (j) : 0≤sealWeight t j :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have posU (U : Finset V) := positive U.card (order ▸ U.card_le_univ)
  have shortBound (U : Finset V) (z : V) (hz : z∈U) :
      (∑ i∈through s U z,sealWeight t i.1.val*h (U \ s i).card)≤h (U.erase z).card-h U.card := by
    rw [budget_sum J bad (fun j _ => size j),card_erase_of_mem hz]
    simp only [J,sum_singleton,Nat.mul_one]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast localBound U z hz)
      (mul_nonneg (nn 1) (positive _ ((Nat.sub_le _ _).trans (order ▸ U.card_le_univ))).le)).trans
        (budget _ (card_pos.mpr ⟨z,hz⟩) (order ▸ U.card_le_univ))
  have longBound : (∑ i : Events K bad,sealWeight t (small t i.1.val)*h (univ \ r i).card)<2*h (univ : Finset V).card := by
    rw [card_univ,order,Fintype.sum_sigma]
    apply lt_of_le_of_lt _ tail
    rw [← sum_attach K (fun j => (count j : ℚ)*(sealWeight t (small t j)*h (3*t-3*small t j)))]
    apply sum_le_sum
    intro j _
    have eq (x : ↥(bad j.val)) :
        (univ \ shortSide t j.val x.val).card=3*t-3*small t j.val := by
      rw [card_sdiff (subset_univ _),card_univ,order,short_size t _ order _ (size _ _ x.property)]
    simp only [r,eq,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast globalBound _ j.property)
      (mul_nonneg (nn _) (positive _ (Nat.sub_le _ _)).le)
  obtain ⟨L,first,last⟩ := below s (fun i => sealEvent (s i)) (fun i => sealWeight t i.1.val)
    r e (fun i => sealWeight t (small t i.1.val)) 2
    (fun i => card_pos.mp (by
      change 0<i.2.val.card
      have hj : i.1.val=1 := mem_singleton.mp i.1.property
      rw [size _ _ i.2.property,hj]; decide))
    (fun _ => nn _) (fun _ => nn _)
    (fun i => seal_lopsided t order s _ _ (size _ _ i.2.property))
    (fun i => by
      change Against s _ (shortSide t _ _) (sealEvent i.2.val) _
      rw [←short_event t i.1.val i.2.val]
      exact seal_lopsided t order s _ _ (short_size t _ order _ (size _ _ i.2.property)))
    (fun U => h U.card) posU shortBound (by simpa using longBound)
  have existHost : ∃ p : V,∀ i∈hits e L,p∈i.2.val := by
    by_cases non : (hits e L).Nonempty
    · obtain ⟨i,hi⟩ := non
      have jpos : 2≤i.1.val := (mem_filter.mp i.1.property).2
      obtain ⟨p,hp⟩ := card_pos.mp (show 0<i.2.val.card by rw [size _ _ i.2.property]; omega)
      refine ⟨p,fun k hk => ?_⟩
      have same := card_le_one.mp (show (hits e L).card≤1 by omega) k hk i hi
      exact same ▸ hp
    · exact ⟨Classical.arbitrary V,fun k hk => False.elim (non ⟨k,hk⟩)⟩
  obtain ⟨p,cover⟩ := existHost
  refine ⟨L,p,?_⟩
  intro j pos lt X hx hit
  by_cases one : j=1
  · subst j
    exact False.elim (first ⟨⟨1,by simp [J]⟩,X,hx⟩ hit)
  · let i : Events K bad := ⟨⟨j,mem_filter.mpr ⟨mem_range.mpr lt,by omega⟩⟩,X,hx⟩
    exact cover i (mem_filter.mpr ⟨mem_univ _,hit⟩)

end WildSieve.LeafSieve
