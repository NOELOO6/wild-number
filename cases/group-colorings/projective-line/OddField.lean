import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace WildProjective
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def K (x y : F) := (x-y)⁻¹
omit [Fintype F] [DecidableEq F] in
private theorem self (x : F) : K x x = 0 := by simp [K]
omit [Fintype F] [DecidableEq F] in
private theorem skew (x y : F) : K x y = -K y x := by
  rw [K, K, ← inv_neg, neg_sub]

private def differences (x : F) : F ≃ F where
  toFun := K x
  invFun z := x-z⁻¹
  left_inv y := by simp [K]
  right_inv z := by simp [K]

private def scaleBy (b : F) (hb : b ≠ 0) : F ≃ F where
  toFun x := b*x
  invFun x := b⁻¹*x
  left_inv x := by simp [←mul_assoc,hb]
  right_inv x := by simp [←mul_assoc,hb]

omit [DecidableEq F] in
private theorem powerSum (b : F) (hb : b ≠ 0) (i : Nat) (h : b^i ≠ 1) :
    ∑ x : F, x^i = 0 := by
  have e := (scaleBy b hb).sum_comp (fun x : F => x^i)
  change (∑ x : F, (b*x)^i) = _ at e
  simp only [mul_pow,←mul_sum] at e
  exact (mul_eq_zero.mp (show (b^i-1)*(∑ x : F, x^i) = 0 by rw [sub_mul,one_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr h)

omit [DecidableEq F] in
private theorem harmonic (b : F) (hb : b ≠ 0) (i : Nat) (h : b^i ≠ 1) (x : F) :
    ∑ y : F, (K x y)^i = 0 :=
  ((differences x).sum_comp (fun v : F => v^i)).trans (powerSum b hb i h)

omit [Fintype F] in
private theorem fractions (x z b : F) (xz : x ≠ z) :
    K x b * K b z = K x z*(K x b+K b z) -
      (if b=x then (K x z)^2 else 0) - (if b=z then (K x z)^2 else 0) := by
  by_cases bx : b=x
  · subst b; simp [self,xz]; ring
  by_cases bz : b=z
  · subst b; simp [self,Ne.symm xz]; ring
  simp only [bx,bz,if_false,sub_zero,K]
  field_simp [sub_ne_zero.mpr xz,sub_ne_zero.mpr (Ne.symm bx),sub_ne_zero.mpr bz]

private theorem kernelSquare (x z : F) (h₁ : ∀ a : F, ∑ b : F, K a b=0)
    (h₂ : ∀ a : F, ∑ b : F, (K a b)^2=0) :
    ∑ b : F, K x b * K b z = -(2*(K x z)^2) := by
  by_cases eq : x=z
  · subst z
    calc
      _ = ∑ b : F, -((K x b)^2) := by
        apply sum_congr rfl; intro b _; rw [skew b x]; ring
      _ = _ := by simp [h₂,self]
  have rev : ∑ b : F, K b z=0 := by
    calc
      _ = ∑ b : F, -(K z b) := by apply sum_congr rfl; intro b _; exact skew _ _
      _ = 0 := by simp [h₁]
  simp_rw [fractions x z _ eq]
  simp [sum_sub_distrib,←mul_sum,sum_add_distrib,h₁,rev]
  ring

omit [Fintype F] in
private theorem star (x b c : F) :
    K x b * K x c = K b c*(K x b-K x c) +
      (if b=c then (K x b)^2 else 0) + (if b=x then (K x c)^2 else 0) +
      (if c=x then (K x b)^2 else 0) := by
  by_cases bc : b=c
  · subst c; by_cases bx : b=x
    · subst b; simp [self]
    · simp [self,bx]; ring
  by_cases bx : b=x
  · subst b; simp [self,bc,Ne.symm bc]; ring
  by_cases cx : c=x
  · subst c; simp [self,bc,skew b x]; ring
  simp only [bc,bx,cx,if_false,add_zero,K]
  field_simp [sub_ne_zero.mpr bc,sub_ne_zero.mpr (Ne.symm bx),sub_ne_zero.mpr (Ne.symm cx)]

private theorem squaredKernel (d : F → F) (two : (2:F) ≠ 0)
    (h₁ : ∀ a : F, ∑ b : F, K a b = 0) (h₂ : ∀ a : F, ∑ b : F, (K a b)^2 = 0)
    (hd : ∀ a : F, ∑ b : F, K a b*d b = 0) (x : F) : ∑ b : F, (K x b)^2*d b = 0 := by
  have H : (∑ b : F, ∑ c : F, (K x b * K b c)*d c) = 0 := by
    simp only [mul_assoc, ←mul_sum, hd, mul_zero, sum_const_zero]
  rw [sum_comm] at H
  simp_rw [← sum_mul] at H
  simp_rw [kernelSquare _ _ h₁ h₂] at H
  simp only [neg_mul, mul_assoc, ←mul_sum,
    sum_neg_distrib, neg_eq_zero] at H
  exact (mul_eq_zero.mp H).resolve_left two

private theorem squaredValues (d : F → F)
    (hd : ∀ a : F, ∑ b : F, K a b*d b = 0)
    (h₂ : ∀ a : F, ∑ b : F, (K a b)^2*d b = 0) (x : F) :
    ∑ b : F, (K x b)^2*(d b)^2 = 0 := by
  have rev (c : F) : ∑ b : F, K b c*d b = 0 := by
    calc
      _ = ∑ b : F, -(K c b*d b) := by
        apply sum_congr rfl; intro b _; rw [skew b c,neg_mul]
      _ = 0 := by simp [hd]
  have identity (b c : F) :
      (K x b*d b)*(K x c*d c) =
       (K x b*d b)*(K b c*d c) - (K b c*d b)*(K x c*d c) +
       (if b=c then (K x b)^2*(d b)^2 else 0) +
       (if b=x then d x*((K x c)^2*d c) else 0) +
       (if c=x then ((K x b)^2*d b)*d x else 0) := by
    calc
      _ = (K x b*K x c)*(d b*d c) := by ring
      _ = _ := by
        rw [star]
        split_ifs <;> subst_vars <;> ring
  have H : (∑ b : F, ∑ c : F, (K x b*d b)*(K x c*d c)) = 0 := by
    simp only [←mul_sum,hd,mul_zero,sum_const_zero]
  have opposite : (∑ b : F, ∑ c : F, (K b c*d b)*(K x c*d c)) = 0 := by
    rw [sum_comm]
    simp only [←sum_mul,rev,zero_mul,sum_const_zero]
  simp_rw [identity] at H
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,hd,mul_zero,sum_const_zero,opposite,
    sub_zero,zero_add] at H
  simp [←sum_mul,←mul_sum,h₂, sum_ite_eq', sum_ite_eq] at H
  exact H

private theorem thirdUnit (large : 3 < Fintype.card F) :
    ∃ b : F, b ≠ 0 ∧ b ≠ 1 ∧ b^2 ≠ 1 := by
  classical
  have n : ({0,1,-1} : Finset F).card ≤ 3 := by
    have h := card_insert_le (0:F) ({1,-1} : Finset F)
    have k := card_insert_le (1:F) ({-1} : Finset F)
    simp only [card_singleton] at k
    omega
  obtain ⟨b,_,out⟩ := exists_mem_not_mem_of_card_lt_card
    (s := ({0,1,-1} : Finset F)) (t := univ) (by simpa using lt_of_le_of_lt n large)
  simp only [mem_insert,mem_singleton,not_or] at out
  refine ⟨b,out.1,out.2.1,fun h => ?_⟩
  have mul : (b-1)*(b+1)=0 := by calc
    _ = b^2-1 := by ring
    _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp mul with h|h
  · exact out.2.1 (sub_eq_zero.mp h)
  · exact out.2.2 (eq_neg_of_add_eq_zero_left h)

private def shift : F ≃ F where
  toFun x := x+1
  invFun x := x-1
  left_inv x := by simp
  right_inv x := by simp

/-- The completed partner table of a fixed-point-free projective palette
    would make every one of these finite rows a permutation. -/
theorem no_projective_palette (large : 3 < Fintype.card F) (two : (2:F) ≠ 0)
    (d : F → F) (nonzero : ∀ b, d b ≠ 0)
    (rows : ∀ x, Function.Bijective (fun b => b + K x b*d b)) : False := by
  classical
  obtain ⟨a,ha,h1,h2⟩ := thirdUnit large
  have harm1 (x : F) : ∑ b : F, K x b = 0 := by
    simpa using harmonic a ha 1 (by simpa using h1) x
  have harm2 := harmonic a ha 2 h2
  let e (x : F) := Equiv.ofBijective _ (rows x)
  have first (x : F) : ∑ b : F, K x b*d b = 0 := by
    have h := (e x).sum_comp (fun b => b)
    change (∑ b : F, (b+K x b*d b)) = _ at h
    simpa [sum_add_distrib] using h
  have hker := squaredKernel d two harm1 harm2 first
  have sq := squaredValues d first hker
  have same (x : F) : (∑ b : F, d b) = d x := by
    have second := (e x).sum_comp (fun b => b^2)
    change (∑ b : F, (b+K x b*d b)^2) = _ at second
    have expand (b : F) : (b+K x b*d b)^2 = b^2 + (2*x)*(K x b*d b)
        - 2*(d b-(if b=x then d x else 0)) + (K x b)^2*(d b)^2 := by
      by_cases eq : b=x
      · subst b; simp [self]
      simp only [eq,if_false,sub_zero,K]
      field_simp [sub_ne_zero.mpr (Ne.symm eq)]
      ring
    simp_rw [expand] at second
    simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,first,sq,mul_zero,add_zero,
      sum_ite_eq',mem_univ,if_true] at second
    have h : 2*((∑ b : F, d b)-d x) = 0 := sub_eq_self.mp second
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two)
  have ones : (∑ _ : F, (1:F)) = 0 := by
    have h := (shift (F := F)).sum_comp (fun b => b)
    change (∑ b : F, (b+1)) = (∑ b : F, b) at h
    simpa [sum_add_distrib] using h
  have constant : ∀ b, d b = d 0 := fun b => (same b).symm.trans (same 0)
  have zero : (∑ b : F, d b) = 0 := by
    calc
      _ = ∑ _ : F, d 0 * 1 := by simp only [mul_one]; exact sum_congr rfl (fun b _ => constant b)
      _ = 0 := by rw [←mul_sum,ones,mul_zero]
  exact nonzero 0 ((same 0).symm.trans zero)

/-- Projective involution with infinity partner b, in affine coordinates.
    The point at infinity is represented by none. -/
def partner (b d : F) : Option F → Option F
  | none => some b
  | some x => if x=b then none else some (b+K x b*d)

theorem no_factorization (large : 3 < Fintype.card F) (two : (2:F) ≠ 0)
    (d : F → F) (nonzero : ∀ b, d b ≠ 0)
    (moving : ∀ b x, partner b (d b) x ≠ x)
    (disjoint : ∀ b c, b ≠ c → ∀ x, partner b (d b) x ≠ partner c (d c) x) : False := by
  apply no_projective_palette large two d nonzero
  intro x
  apply Function.Injective.bijective_of_finite
  intro b c same
  by_contra ne
  change b+K x b*d b = c+K x c*d c at same
  by_cases bx : x=b
  · subst b
    simp only [self,zero_mul,add_zero] at same
    exact moving c (some x) (by simp [partner,ne,same.symm])
  by_cases cx : x=c
  · subst c
    simp only [self,zero_mul,add_zero] at same
    exact moving b (some x) (by simp [partner,bx,same])
  exact disjoint b c ne (some x) (by simp [partner,bx,cx,same])

#print axioms no_factorization
end WildProjective
