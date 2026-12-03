import Moments
import Mathlib.Data.Fintype.BigOperators
import Spectral

namespace WildCore
open Finset Spectral
variable {σ α β : Type*} [Fintype σ] [DecidableEq α]

/-- Relabeling the sample space to transport fibers makes the distribution uniform
    on the given orbit. Surjectivity need not be proved separately. -/
theorem orbitSum (O : Finset α) (X : σ → α) (hx : ∀ s, X s ∈ O)
    (transport : ∀ a ∈ O, ∀ b ∈ O, ∃ t : σ ≃ σ, ∀ s, X s = a ↔ X (t s) = b)
    (h : α → ℚ) :
    (O.card:ℚ) * (∑ s, h (X s)) = (Fintype.card σ:ℚ)*(∑ a ∈ O, h a) := by
  let N a := ∑ s, if X s = a then (1:ℚ) else 0
  have equ (a) (ha : a ∈ O) (b) (hb : b ∈ O) : N a = N b := by
    obtain ⟨t,ht⟩ := transport a ha b hb
    unfold N
    rw [← t.sum_comp (fun s => if X s = b then (1:ℚ) else 0)]
    simp only [← ht]
  have expand (g : α → ℚ) : (∑ a ∈ O, N a*g a) = ∑ s, g (X s) := by
    simp only [N,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    simp [hx]
  have size (a) (ha : a ∈ O) : (O.card:ℚ)*N a = Fintype.card σ := by
    have H := expand (fun _ => 1)
    simp only [mul_one] at H
    calc
      _ = ∑ _b ∈ O, N a := by simp
      _ = ∑ b ∈ O, N b := sum_congr rfl (fun b hb => equ a ha b hb)
      _ = _ := by simpa using H
  rw [← expand h,mul_sum,mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [← mul_assoc,size a ha]

theorem pairOrbit [Fintype α] [DecidableEq β] (X Y : σ → α) (shape : α → α → β) (r : β)
    (W : ℚ) (hw : W ≠ 0)
    (hs : ∀ s, shape (X s) (Y s) = r)
    (valency : ∀ a, ∑ b, (if shape a b = r then (1:ℚ) else 0) = W)
    (transport : ∀ a b c d, shape a b = r → shape c d = r →
      ∃ t : σ ≃ σ, ∀ s, (X s = a ∧ Y s = b) ↔ (X (t s) = c ∧ Y (t s) = d))
    (f : α → ℚ) :
    (Fintype.card α:ℚ)*(∑ x, f (X x)*f (Y x)) =
      (Fintype.card σ:ℚ)*dot f (act (fun y z => if shape y z = r then 1/W else 0) f) := by
  let O := (univ : Finset (α × α)).filter (fun p => shape p.1 p.2 = r)
  have hsum (g : α × α → ℚ) : (∑ p ∈ O, g p) =
      ∑ a, ∑ b, if shape a b = r then g (a,b) else 0 := by
    simp only [O,sum_filter,Fintype.sum_prod_type]
  have hsize : (O.card:ℚ) = (Fintype.card α:ℚ)*W := by
    simpa [valency] using hsum (fun _ => 1)
  have hO : ∀ s, (X s,Y s) ∈ O := by simp [O,hs]
  have ht : ∀ a ∈ O, ∀ b ∈ O, ∃ t : σ ≃ σ, ∀ s,
      (X s,Y s) = a ↔ (X (t s),Y (t s)) = b := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd
    obtain ⟨t,h⟩ := transport a b c d (mem_filter.mp hab).2 (mem_filter.mp hcd).2
    exact ⟨t,by simpa only [Prod.mk.injEq] using h⟩
  have H := orbitSum O (fun s => (X s,Y s)) hO ht (fun p => f p.1*f p.2)
  rw [hsize,hsum] at H
  have ident : W*dot f (act (fun y z => if shape y z = r then 1/W else 0) f) =
      ∑ a, ∑ b, if shape a b = r then f a*f b else 0 := by
    simp only [dot,act,mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases e : shape a b = r
    · simp only [if_pos e]
      rw [mul_left_comm W,← mul_assoc W]
      simp [hw]
    · simp [e]
  apply mul_left_cancel₀ hw
  rw [mul_left_comm W (Fintype.card σ:ℚ),ident,← mul_assoc,mul_comm W]
  exact H

end WildCore
#print axioms WildCore.pairOrbit

namespace WildCore
open Finset Spectral

/-- Each failed split has at least one witnessing color. -/
theorem splitCost {δ γ : Type*} [Fintype δ] [Fintype γ]
    (p : δ → ℚ) (fail : γ → δ → Prop) [DecidableRel fail]
    (hp : ∀ d, 0 ≤ p d) (hone : ∑ d, p d = 1)
    (hall : ∀ d, ∃ i, fail i d) :
    1 ≤ ∑ i, ∑ d, if fail i d then p d else 0 := by
  rw [← hone,sum_comm]
  apply sum_le_sum
  intro d _
  obtain ⟨i,hi⟩ := hall d
  have H := single_le_sum (s := univ) (f := fun j => if fail j d then p d else 0)
    (fun j _ => by by_cases h : fail j d <;> simp [hp,h]) (mem_univ i)
  simpa only [if_pos hi] using H

/-- Counting criterion for a family of objects uniformly relabeled together.
    The two orbit identities are unnormalized finite-sum identities. -/
theorem countFromOrbits {α β ι κ γ σ : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Fintype ι] [Fintype γ] [Fintype σ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq σ]
    (shape : α → α → β) (diag : β) (W : β → ℚ)
    (u : ι → β → ℚ) (K : κ → α → α → ℚ) (M : κ → β → β → ℚ)
    (e : ι → κ → ℚ) (ρ : ℚ)
    (hd : ∀ x y, shape x y = diag ↔ x = y) (hw : W diag = 1)
    (hp : ∀ a, 0 < W a) (hu : ∀ i, u i diag = 1)
    (dim : Fintype.card ι = Fintype.card β)
    (hs : ∀ k x y, K k x y = K k y x)
    (counts : ∀ k x y a, M k (shape x y) a =
      ∑ z, if shape z y = a then K k x z else 0)
    (bal : ∀ k a b, W a*M k a b = W b*M k b a)
    (ev : ∀ i k a, act (M k) (u i) a = e i k*u i a)
    (hn : ∀ i j, i ≠ j → ∃ k, e i k ≠ e j k)
    (rel : γ → γ → β) (obj : γ → σ → α)
    (hb : ∀ i j, i ≠ j → ∀ l, u l (rel i j) ≤ ρ ∨ ∀ b, u l b = 1)
    (moveOne : ∀ i a b, ∃ t : σ ≃ σ, ∀ x, obj i x = a ↔ obj i (t x) = b)
    (preserve : ∀ i j x, shape (obj i x) (obj j x) = rel i j)
    (valency : ∀ a r, ∑ b, (if shape a b = r then (1:ℚ) else 0) = W r)
    (moveTwo : ∀ i j, i ≠ j → ∀ a b c d, shape a b = rel i j →
      shape c d = rel i j → ∃ t : σ ≃ σ, ∀ x,
        (obj i x = a ∧ obj j x = b) ↔ (obj i (t x) = c ∧ obj j (t x) = d))
    (g b : Finset σ) (f : α → ℚ) (v μ lower goal : ℚ)
    (hf : ∑ x, f x = 0) (hv : dot f f = (Fintype.card α:ℚ)*v)
    (hg : lower*Fintype.card σ ≤ (g.card:ℚ))
    (cost : ∀ x ∈ b, 1-μ ≤ ∑ i, f (obj i x))
    (num : gap (Fintype.card γ) ρ v μ lower goal) :
    goal*Fintype.card σ ≤ (g.card:ℚ)-b.card := by
  have pos : (0:ℚ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have one (i : γ) (h : α → ℚ) : (Fintype.card α:ℚ)*(∑ x, h (obj i x)) =
      (Fintype.card σ:ℚ)*(∑ y, h y) :=
    orbitSum univ (obj i) (fun _ => mem_univ _) (fun a _ b _ => moveOne i a b) h
  let shift := (Fintype.card γ:ℚ)*(1+((Fintype.card γ:ℚ)-1)*ρ)*v/(1-μ)
  refine countSplits univ g b univ (fun i x => f (obj i x)) v ρ μ lower goal shift
    (subset_univ _) hg ?_ ?_ cost num.1 num.2
  · rw [sum_comm]
    apply sum_eq_zero
    intro i _
    have H := one i f
    rw [hf,mul_zero] at H
    exact (mul_eq_zero.mp H).resolve_left (ne_of_gt pos)
  · intro i _ j _
    apply le_of_mul_le_mul_left _ pos
    by_cases E : i = j
    · subst j
      rw [if_pos rfl,one i (fun x => f x*f x)]
      change (Fintype.card σ:ℚ)*dot f f ≤ _
      rw [hv,card_univ]
      exact le_of_eq (by ring)
    · have two := pairOrbit (obj i) (obj j) shape (rel i j) (W (rel i j))
        (ne_of_gt (hp _)) (preserve i j) (fun a => valency a _) (moveTwo i j E) f
      rw [if_neg E,two]
      have ht := fromSwitchCounts shape diag (rel i j) W u K M e ρ hd hw hp hu dim
        hs counts bal ev hn (hb i j E) f hf
      rw [hv] at ht
      refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans_eq ?_
      rw [card_univ]
      ring
end WildCore
#print axioms WildCore.countFromOrbits
