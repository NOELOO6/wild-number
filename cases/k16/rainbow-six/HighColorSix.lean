import FindRainbow
namespace WildRootedFive
open Finset WildExact WildSieve

variable {A C : Type} [LinearOrder A] [Fintype A] [Fintype C]
omit [Fintype A] [Fintype C] in
theorem inside_insert (F : Factor A C) (c : C) (B : Finset A) {x : A} (hx : x ∉ B) :
    Inside F c (insert x B) = Inside F c B + if F.f c x ∈ B then 1 else 0 := by
  let f := F.f c
  have inv : Function.Involutive f := F.invol c
  have xx : f x ≠ x := (F.moving c x).symm
  have eq (y : A) : f y = x ↔ y = f x :=
    ⟨fun h => (inv y).symm.trans (congrArg f h),fun h => h ▸ inv x⟩
  have h₁ := paired_size inv (F.moving c) B
  have h₂ := paired_size inv (F.moving c) (insert x B)
  change (paired f B).card = 2*Inside F c B at h₁
  change (paired f (insert x B)).card = 2*Inside F c (insert x B) at h₂
  by_cases hit : f x ∈ B
  · have seteq : paired f (insert x B) = insert x (insert (f x) (paired f B)) := by
      ext y
      by_cases a : y=x <;> by_cases b : y=f x <;> simp_all [paired]
    have a : f x ∉ paired f B := by simp [paired,inv x,hx]
    have b : x ∉ insert (f x) (paired f B) := by simp [paired,hx,xx.symm]
    rw [seteq,card_insert_of_not_mem b,card_insert_of_not_mem a] at h₂
    change Inside F c (insert x B) = Inside F c B + if f x ∈ B then 1 else 0
    rw [if_pos hit];omega
  · have seteq : paired f (insert x B) = paired f B := by
      ext y
      by_cases a : y=x <;> by_cases b : y=f x <;> simp_all [paired]
    rw [seteq] at h₂
    change Inside F c (insert x B) = Inside F c B + if f x ∈ B then 1 else 0
    rw [if_neg hit];omega

/-- Number of doubled colors after adjoining one more vertex. -/
def repeatCount (F : Factor A C) (B : Finset A) (x : A) :=
  (univ.filter (fun c => Inside F c (insert x B) = 2)).card

/-- Count repeats over every possible extension of a rainbow set. -/
theorem extension_repeat_sum (F : Factor A C) (B : Finset A) (rain : Rainbow F B) :
    ∑ x ∈ Bᶜ, repeatCount F B x = B.card.choose 2*(B.card-2) := by
  classical
  let used := univ.filter (fun c => 0 < Inside F c B)
  let hits (x : A) := used.filter (fun c => F.f c x ∈ B)
  have size : used.card = B.card.choose 2 := color_count F rain
  have inside (c : C) (hc : c ∈ used) : Inside F c B = 1 := by
    have := (mem_filter.mp hc).2
    have := rain c
    omega
  have row (c : C) (hc : c ∈ used) :
      (Bᶜ.filter (fun x => c ∈ hits x)).card = B.card-2 := by
    have eq : Bᶜ.filter (fun x => c ∈ hits x) = forced (F.f c) B B := by
      ext x
      simp only [hits,mem_filter,mem_compl,hc,true_and,forced,mem_sdiff,mem_image]
      constructor
      · rintro ⟨nx,inn⟩
        exact ⟨⟨F.f c x,inn,F.invol c x⟩,nx⟩
      · rintro ⟨⟨y,hy,rfl⟩,nx⟩
        exact ⟨nx,by rwa [F.invol c y]⟩
    rw [eq,external_size (F.invol c) (F.moving c)]
    change B.card-2*Inside F c B = _
    rw [inside c hc,Nat.mul_one]
  have total : ∑ x ∈ Bᶜ, (hits x).card = B.card.choose 2*(B.card-2) := by
    rw [incidences _ used _ (fun x _ => filter_subset _ _)]
    calc _ = ∑ _ ∈ used, (B.card-2) := sum_congr rfl row
         _ = _ := by simp [size]
  calc
    _ = ∑ x ∈ Bᶜ, (hits x).card := by
      apply sum_congr rfl
      intro x hx
      have nx := mem_compl.mp hx
      apply congrArg Finset.card
      ext c
      simp only [hits,used,mem_filter,mem_univ,true_and,inside_insert F c B nx]
      have := rain c
      split <;> rename_i h <;> simp [h] <;> omega
    _ = _ := total

/-- Extending a rainbow set, choose a vertex adding at most k repeated colors.
    Every color in the enlarged set has multiplicity at most two. -/
theorem extend_few_repeats [DecidableEq C] (F : Factor A C) (B : Finset A)
    (rain : Rainbow F B) (k : Nat)
    (room : B.card.choose 2*(B.card-2) < (k+1)*Bᶜ.card) :
    ∃ x ∉ B, (∀ c,Inside F c (insert x B) ≤ 2) ∧
      (univ.filter (fun c => Inside F c (insert x B) = 2)).card ≤ k := by
  classical
  have total := extension_repeat_sum F B rain
  obtain ⟨x,hx,good⟩ : ∃ x ∈ Bᶜ,repeatCount F B x ≤ k := by
    by_contra! h
    have le : ∑ _ ∈ Bᶜ,(k+1) ≤ ∑ x ∈ Bᶜ,repeatCount F B x :=
      sum_le_sum (fun x hx => h x hx)
    rw [total] at le
    exact (Nat.not_le_of_lt room) (by simpa [Nat.mul_comm] using le)
  have nx := mem_compl.mp hx
  refine ⟨x,nx,fun c => ?_,?_⟩
  · rw [inside_insert F c B nx]
    have := rain c
    split <;> omega
  · exact good

/-- In a counterexample avoiding six-sets on fourteen or fifteen colors,
    each rainbow five-set has at least three extensions with exactly two
    repeated colors. The statement only uses the matching factorization. -/
theorem three_extensions (F : Factor A C) (size : Fintype.card A = 16)
    (B : Finset A) (hb : B.card = 5) (rain : Rainbow F B)
    (avoid : ∀ x ∉ B, 2 ≤ repeatCount F B x) :
    3 ≤ (Bᶜ.filter (fun x => repeatCount F B x = 2)).card := by
  classical
  have total := extension_repeat_sum F B rain
  rw [hb] at total
  change ∑ x ∈ Bᶜ, repeatCount F B x = 30 at total
  have le : ∑ _ ∈ Bᶜ, 3 ≤ ∑ x ∈ Bᶜ, (repeatCount F B x + if repeatCount F B x=2 then 1 else 0) := by
    apply sum_le_sum
    intro x hx
    have := avoid x (mem_compl.mp hx)
    split <;> omega
  rw [sum_add_distrib, total, ←card_filter] at le
  have out : Bᶜ.card=11 := by rw [card_compl,size,hb]
  simp only [sum_const,Nat.nsmul_eq_mul,out] at le
  omega

/-- The extension bound specialized to a rainbow five-set in a factorization
    on sixteen points. -/
theorem six_of_five (F : Factor A C) (size : Fintype.card A = 16)
    (r : A) (S : Finset A) (hr : r ∈ S) (hs : S.card = 5) (rain : Rainbow F S) :
    ∃ B : Finset A, r ∈ B ∧ B.card=6 ∧
      (∀ c, Inside F c B ≤ 2) ∧
      13 ≤ (univ.filter (fun c => 0 < Inside F c B)).card := by
  classical
  have room : S.card.choose 2*(S.card-2) < (2+1)*Sᶜ.card := by
    rw [Finset.card_compl,hs,size]
    decide
  obtain ⟨x,nx,cap,rep⟩ := extend_few_repeats F S rain 2 room
  let B := insert x S
  have sz : B.card=6 := by simp [B,nx,hs]
  refine ⟨B,mem_insert_of_mem hr,sz,cap,?_⟩
  have one (c : C) : Inside F c B =
      (if 0<Inside F c B then 1 else 0) + (if Inside F c B=2 then 1 else 0) := by
    have := cap c
    change Inside F c B ≤ 2 at this
    split <;> split <;> omega
  have sum := sum_inside F B
  rw [sz,show Nat.choose 6 2=15 by decide] at sum
  conv_lhs at sum => arg 2; ext c; rw [one c]
  rw [sum_add_distrib,←card_filter,←card_filter] at sum
  change (univ.filter (fun c => Inside F c B = 2)).card ≤ 2 at rep
  change 13 ≤ (univ.filter (fun c => 0 < Inside F c B)).card
  omega

/-- A six-set in the four-pattern reduction, directly from the original
    coloring. Its fifteen edges use at least thirteen colors. -/
theorem six_through (g : Coloring 16 15) (r : V₁₆) :
    ∃ B : Finset V₁₆, r ∈ B ∧ B.card=6 ∧
      (∀ c, Inside (coloringFactor g) c B ≤ 2) ∧
      13 ≤ (univ.filter (fun c => 0 < Inside (coloringFactor g) c B)).card := by
  obtain ⟨S,hr,hs,rain⟩ := rainbow_five g r
  exact six_of_five (coloringFactor g) (Fintype.card_fin 16) r S hr hs rain

#print axioms six_through
end WildRootedFive
