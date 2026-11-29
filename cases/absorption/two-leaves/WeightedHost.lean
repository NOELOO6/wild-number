import SingleHost

namespace WildSieve.LeafSieve
open Finset
variable {V I J Ω : Type} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
/-- A medium cut costs two and a cut omitting one block costs one. Fewer
    than four units guarantee a point common to every realized cut. -/
theorem weighted_host (t : Nat) (ht : 4≤t) (order : Fintype.card V=3*t)
    (medium : I → Finset V) (large : J → Finset V) (A : Finset I) (B : Finset J)
    (ms : ∀ i∈A,3<(medium i).card) (ls : ∀ j∈B,(large j)ᶜ.card=3)
    (few : 2*A.card+B.card<4) :
    ∃ p : V,(∀ i∈A,p∈medium i) ∧ ∀ j∈B,p∈large j := by
  classical
  let outside := B.biUnion (fun j => (large j)ᶜ)
  have cover : outside.card≤3*B.card := by
    apply card_biUnion_le.trans
    simp only [sum_congr rfl ls,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
    exact le_rfl
  have avoids (p : V) (no : p∉outside) : ∀ j∈B,p∈large j := fun j hj => not_not.mp
    (fun np => no (mem_biUnion.mpr ⟨j,hj,mem_compl.mpr np⟩))
  by_cases non : A.Nonempty
  · obtain ⟨i,hi⟩ := non
    have ac := card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
    have bound := ms i hi
    obtain ⟨p,pm,po⟩ := not_subset.mp (show ¬medium i⊆outside from fun sub => by
      have le := card_le_card sub; omega)
    exact ⟨p,fun j hj => (card_le_one.mp (show A.card≤1 by omega) i hi j hj) ▸ pm,avoids p po⟩
  · obtain ⟨p,_,po⟩ := not_subset.mp (show ¬(univ : Finset V)⊆outside from fun sub => by
      have le := card_le_card sub; rw [card_univ,order] at le; omega)
    exact ⟨p,fun i hi => False.elim (non ⟨i,hi⟩),avoids p po⟩

/-- Incidences on the family of surviving layouts, with integer weights. -/
theorem below_on [DecidableEq Ω] (A : Finset Ω) (e : I → Finset Ω) (f : J → Finset Ω)
    (price : 2*(∑ i,(A∩e i).card)+(∑ j,(A∩f j).card)<4*A.card) :
    ∃ x∈A,2*(hits e x).card+(hits f x).card<4 := by
  classical
  have count {K : Type} [Fintype K] (g : K → Finset Ω) :
      (∑ x∈A,(hits g x).card)=∑ i,(A∩g i).card := by
    simp only [hits,card_filter]; rw [sum_comm]; congr 1; funext i
    rw [←card_filter,filter_mem_eq_inter]
  by_contra! bad
  have le := sum_le_sum bad
  simp only [sum_add_distrib,←mul_sum,count,sum_const,nsmul_eq_mul,Nat.cast_id] at le
  omega

end WildSieve.LeafSieve
