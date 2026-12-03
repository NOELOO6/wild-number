import RootedFive

namespace WildRootedFive
open Finset WildExact WildSieve
set_option maxRecDepth 10000
abbrev V₁₆ := Fin 16
abbrev K := Fin 15

def through (r : V₁₆) := (univ.powersetCard 5).filter (fun s : Finset V₁₆ => r ∈ s)
noncomputable def doubles (g : Coloring 16 15) (s : Finset V₁₆) :=
  univ.filter (fun c : K => 4 ≤ (inner (mate g c) s).card)

theorem doubled_iff (g : Coloring 16 15) (s : Finset V₁₆) (c : K) :
    c ∈ doubles g s ↔ 2 ≤ Inside (coloringFactor g) c s := by
  have eq := paired_size (mate_involutive g c) (fun x => (mate_spec g c x).1) s
  have same : inner (mate g c) s = paired (mate g c) s := by ext x; simp [inner,paired]
  rw [← same] at eq
  have iden : Inside (coloringFactor g) c s = (lowerEnds (mate g c) s).card := rfl
  simp only [doubles,mem_filter,mem_univ,true_and,eq,iden]
  omega

theorem at_most_five (g : Coloring 16 15) (s : Finset V₁₆) (hs : s.card = 5) :
    (doubles g s).card ≤ 5 := by
  have le : ∑ c ∈ doubles g s, 2 ≤ ∑ c ∈ doubles g s, Inside (coloringFactor g) c s :=
    sum_le_sum (fun c hc => (doubled_iff g s c).mp hc)
  have bound : ∑ c ∈ doubles g s, Inside (coloringFactor g) c s ≤
      ∑ c, Inside (coloringFactor g) c s :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_inside,hs] at bound
  rw [show Nat.choose 5 2 = 10 by decide] at bound
  simp at le
  omega

theorem incidences {A B : Type} [DecidableEq B] (s : Finset A) (p : Finset B)
    (f : A → Finset B) (sub : ∀ a ∈ s, f a ⊆ p) :
    ∑ a ∈ s, (f a).card = ∑ b ∈ p, (s.filter (fun a => b ∈ f a)).card := by
  classical
  calc
    _ = ∑ a ∈ s, ∑ b ∈ p, if b ∈ f a then 1 else 0 := by
      apply sum_congr rfl
      intro a ha
      rw [← card_filter]
      congr 1
      ext b
      simp only [mem_filter]
      exact ⟨fun h => ⟨sub a ha h,h⟩,And.right⟩
    _ = _ := by rw [sum_comm]; simp only [card_filter]

theorem total_doubles (g : Coloring 16 15) (r : V₁₆) :
    ∑ s ∈ through r, (doubles g s).card = 1575 := by
  rw [incidences _ (univ : Finset K) _ (fun _ _ => subset_univ _)]
  have eq (a : K) : (through r).filter (fun s => a ∈ doubles g s) =
      family (mate g a) (mate g a) r := by
    ext s
    simp [through,doubles,family,and_assoc]
  simp_rw [eq]
  have count (a : K) : (family (mate g a) (mate g a) r).card=105 := by
    obtain ⟨c,hc⟩ := exists_ne a
    exact (color_incidences g a c hc r).1
  simp_rw [count]
  decide

theorem pair_doubles (g : Coloring 16 15) (r : V₁₆) :
    1050 ≤ ∑ s ∈ through r, (doubles g s).offDiag.card := by
  let p := (univ : Finset K).offDiag
  have sub (s : Finset V₁₆) : (doubles g s).offDiag ⊆ p := by
    intro x hx
    simpa [p,mem_offDiag] using (mem_offDiag.mp hx).2.2
  rw [incidences _ p _ (fun s _ => sub s)]
  calc
    1050 = ∑ _ ∈ p, 5 := by simp [p, offDiag_card]
    _ ≤ _ := by
      apply sum_le_sum
      rintro ⟨a,c⟩ h
      have ac : a ≠ c := (mem_offDiag.mp h).2.2
      have eq : (through r).filter (fun s => (a,c) ∈ (doubles g s).offDiag) =
          family (mate g a) (mate g c) r := by
        ext s
        simp [through,doubles,family,mem_offDiag,ac,and_assoc]
      rw [eq]
      exact (color_incidences g a c ac.symm r).2

end WildRootedFive
