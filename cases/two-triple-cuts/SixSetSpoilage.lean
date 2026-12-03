import SixSetLabels

set_option maxRecDepth 16384
namespace WildNumber.SquareColorings
open Finset WildExact WildNumber.ManySquares
noncomputable section

private theorem inside_iff (g : G) (s : Finset V) (r : V) (b : Finset V) :
    b ∈ interiorMarks g r s ↔ b ∈ blocks g ∧ r∈b ∧ b.erase r ⊆ s := mem_filter

def intrinsicTriples (g : G) (r : V) (s : Finset V) : Sets :=
  (interiorMarks g r s).image (fun b => b.erase r)

def spoiledDivisions (g : G) (r : V) (s : Finset V) : Finset Sets :=
  (intrinsicTriples g r s).image (fun t => {t,s \ t})

theorem intrinsic_three (g : G) (r : V) (s : Finset V) {t : Finset V}
    (ht : t ∈ intrinsicTriples g r s) : t ⊆ s ∧ t.card=3 := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  obtain ⟨mark,root,sub⟩ := (inside_iff g s r b).mp hb
  exact ⟨sub,by rw [card_erase_of_mem root,four g b mark]⟩

theorem intrinsic_card (g : G) (r : V) (s : Finset V) :
    (intrinsicTriples g r s).card = (interiorMarks g r s).card := by
  classical
  apply card_image_of_injOn
  intro a ha b hb he
  have e := congrArg (insert r) he
  simpa only [insert_erase ((inside_iff g s r a).mp ha).2.1,
              insert_erase ((inside_iff g s r b).mp hb).2.1] using e

theorem two_halves (g : G) (r : V) (s : Finset V) :
    (intrinsicTriples g r s).card ≤ 2*(spoiledDivisions g r s).card := by
  classical
  let cuts := spoiledDivisions g r s
  have cover : intrinsicTriples g r s ⊆ cuts.biUnion id := by
    intro t ht
    rw [Finset.mem_biUnion]
    change ∃ part ∈ cuts, t ∈ part
    refine ⟨{t,s \ t},?_,mem_insert_self _ _⟩
    change {t,s \ t} ∈ (intrinsicTriples g r s).image _
    exact mem_image.mpr ⟨t,ht,rfl⟩
  have max (part : Sets) (h : part ∈ cuts) : part.card ≤ 2 := by
    obtain ⟨t,_,rfl⟩ := (mem_image.mp h : ∃ t ∈ intrinsicTriples g r s, {t,s \ t} = part)
    exact card_le_two
  have size : (∑ part ∈ cuts, part.card) ≤ ∑ _ ∈ cuts, 2 := sum_le_sum max
  calc (intrinsicTriples g r s).card ≤ (cuts.biUnion id).card := card_le_card cover
       _ ≤ ∑ part ∈ cuts, part.card := card_biUnion_le
       _ ≤ ∑ _ ∈ cuts, 2 := size
       _ = _ := by simp [cuts,Nat.mul_comm]

/-- A closed six-set of an actual factorization contributes one six-cycle
per unordered pair of its closing colors. Each of its intrinsic triples
spoils its division into that triple and its complement. -/
theorem charge_of_sixset (g : G) (r : V) (s : Finset V) (hs : s.card=6)
    (ordinary : r ∉ s) (closed : (closingColors g s).Nonempty) :
    let t := (closingColors g s).card
    let a := (intrinsicTriples g r s).card
    let spoiled := (spoiledDivisions g r s).card
    6*(t.choose 2) + 5*(t-1) + t*a ≤ 2*(10*(t-1)+spoiled) := by
  dsimp only
  have cap := sixset_root_capacity g r s hs ordinary
  rw [← intrinsic_card] at cap
  have nonzero := Finset.card_pos.mpr closed
  exact WildSieve.SixSetCycles.local_charge _ _ _ nonzero (by omega) cap (two_halves g r s)

#print axioms charge_of_sixset

end
end WildNumber.SquareColorings
