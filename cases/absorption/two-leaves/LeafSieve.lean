import SplitLayout
import PlantedCuts
import Mathlib.Tactic.Ring

namespace WildSieve.LeafSieve
open Finset
variable {V I J Ω : Type} [DecidableEq V] [Fintype V] [Fintype I] [Fintype J] [Fintype Ω] [DecidableEq Ω]

open Classical in
noncomputable def hits (e : J → Finset Ω) (x : Ω) : Finset J := univ.filter fun j => x∈e j

/-- A bounded number of exceptional events may be repaired after the
    layout is chosen. Count their incidences on layouts surviving the sieve. -/
theorem below [Nonempty Ω] (s : I → Finset V) (E : I → Finset Ω) (p : I → ℚ)
    (s' : J → Finset V) (E' : J → Finset Ω) (p' : J → ℚ) (k : Nat)
    (ne : ∀ i, (s i).Nonempty) (hp : ∀ i,0≤p i) (hq : ∀ j,0≤p' j)
    (short : ∀ i,Against s E (s i) (E i) (p i))
    (long : ∀ j,Against s E (s' j) (E' j) (p' j))
    (H : Finset V → ℚ) (pos : ∀ U,0<H U)
    (budget : ∀ U z,z∈U → ∑ i∈through s U z,p i*H (U \ s i) ≤ H (U.erase z)-H U)
    (tail : ∑ j,p' j*H (univ \ s' j) < k*H univ) :
    ∃ x,(∀ i,x∉E i) ∧ (hits E' x).card<k := by
  classical
  let Z (U : Finset V) : ℚ := (avoid s E U).card
  have ctl := ratios s p Z H (fun _ => Nat.cast_nonneg _) pos hp (loss_from_events s E p short) budget
  have empty : avoid s E ∅=univ := eq_univ_of_forall (fun x =>
    mem_avoid.mpr (fun i hi => False.elim ((ne i).ne_empty (subset_empty.mp hi))))
  have positive : 0<Z univ := by
    have z0 : 0<Z ∅ := by simp [Z,empty,Fintype.card_pos]
    exact pos_of_mul_pos_right ((mul_pos (pos univ) z0).trans_le (ctl univ ∅ (empty_subset _))) (pos ∅).le
  let A := avoid s E univ
  by_contra! miss
  have lower : k*A.card ≤ ∑ j,(A.filter (fun x => x∈E' j)).card := by
    calc
      k*A.card = ∑ _∈A,k := by simp [Nat.mul_comm]
      _ ≤ ∑ x∈A,(hits E' x).card := sum_le_sum (fun x hx =>
        miss x (fun i => mem_avoid.mp hx i (subset_univ _)))
      _ = _ := by simp only [hits,card_filter]; rw [sum_comm]
  have upper (j) : (A.filter (fun x => x∈E' j)).card ≤
      (E' j ∩ avoid s E (univ \ s' j)).card := by
    apply card_le_card
    intro x hx
    obtain ⟨ax,ex⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨ex,mem_avoid.mpr (fun i _ => mem_avoid.mp ax i (subset_univ _))⟩
  have mass : k*Z univ ≤ ∑ j,p' j*Z (univ \ s' j) := by
    calc
      k*Z univ ≤ ∑ j,((A.filter (fun x => x∈E' j)).card : ℚ) := by
        change (k : ℚ)*(A.card : ℚ) ≤ _
        exact_mod_cast lower
      _ ≤ _ := sum_le_sum (fun j _ => (show ((A.filter (fun x => x∈E' j)).card : ℚ) ≤ _ by
        exact_mod_cast upper j).trans (long j _ disjoint_sdiff))
  have rhs : H univ * (∑ j,p' j*Z (univ \ s' j)) ≤ (∑ j,p' j*H (univ \ s' j))*Z univ := by
    rw [mul_sum,sum_mul]
    simpa only [mul_comm,mul_left_comm,mul_assoc] using sum_le_sum (s:=(univ : Finset J))
      (fun j _ => mul_le_mul_of_nonneg_left (ctl univ (univ \ s' j) (subset_univ _)) (hq j))
  have bad := ((mul_le_mul_of_nonneg_left mass (pos univ).le).trans rhs).trans_lt
    (mul_lt_mul_of_pos_right tail positive)
  linarith only [show H univ*(k*Z univ)=(k*H univ)*Z univ by ring, bad]

theorem seal_complement (X : Finset V) : sealEvent X=sealEvent Xᶜ := by
  classical
  have to_compl (Y : Finset V) (L : Layout (univ : Finset V)) (hit : L∈sealEvent Y) : L∈sealEvent Yᶜ := by
    obtain ⟨M,sub⟩ := mem_seal.mp hit
    refine mem_seal.mpr ⟨⟨L.val \ M.val,L.property.1.sub sdiff_subset,?_⟩,sdiff_subset⟩
    rw [L.property.1.remove sub,L.property.2,M.property.2]
    exact (compl_eq_univ_sdiff Y).symm
  ext L
  exact ⟨to_compl X L,fun h => by simpa using to_compl Xᶜ L h⟩

end WildSieve.LeafSieve
