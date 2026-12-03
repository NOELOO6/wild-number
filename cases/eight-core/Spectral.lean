import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-! Rational covariance estimate for a finite family of radial kernels. -/
namespace WildCore.Spectral
open Finset
variable {α ι κ : Type*} [Fintype α] [Fintype ι]

def act (K : α → α → ℚ) (f : α → ℚ) (x : α) : ℚ :=
  ∑ y, K x y * f y

def dot (u v : α → ℚ) : ℚ := ∑ x, u x * v x

theorem adjoint (K : α → α → ℚ) (h : ∀ x y, K x y = K y x) (u v : α → ℚ) :
    dot (act K u) v = dot u (act K v) := by
  simp only [dot,act,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [h y x]
  ring

theorem orth (K : α → α → ℚ) (h : ∀ x y, K x y = K y x) (u v : α → ℚ)
    (a b : ℚ) (ha : ∀ x, act K u x = a*u x) (hb : ∀ x, act K v x = b*v x)
    (e : a ≠ b) : dot u v = 0 := by
  have H := adjoint K h u v
  simp only [dot,ha,hb,mul_assoc,mul_left_comm (u _) b,← mul_sum] at H
  by_contra hn
  exact e (mul_right_cancel₀ hn H)

theorem act_columns (K L : α → α → ℚ) (z : ℚ)
    (h : ∀ x y, ∑ t, K x t * L t y = z * L x y) (f : α → ℚ) (x : α) :
    act K (act L f) x = z * act L f x := by
  simp only [act,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,h]

theorem expand (A : α → α → ℚ) (P : ι → α → α → ℚ) (w : ι → ℚ)
    (h : ∀ x y, A x y = ∑ i, w i * P i x y) (f : α → ℚ) (x : α) :
    act A f x = ∑ i, w i * act (P i) f x := by
  simp only [act,h,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem dot_expand (u : ι → α → ℚ) (w : ι → ℚ) (f : α → ℚ) :
    dot f (fun x => ∑ i, w i*u i x) = ∑ i, w i*dot f (u i) := by
  simp only [dot,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

theorem project (u : ι → α → ℚ) (f : α → ℚ) (hf : ∀ x, f x = ∑ i, u i x)
    (h : ∀ i j, i ≠ j → dot (u i) (u j) = 0) (j : ι) :
    dot f (u j) = dot (u j) (u j) := by
  classical
  simp only [dot,hf,sum_mul]
  rw [sum_comm]
  exact sum_eq_single j (fun i _ hij => h i j hij) (by simp)
end WildCore.Spectral

namespace WildCore.Spectral
open Finset
variable {α ι κ : Type*} [Fintype α] [Fintype ι]

/-- The columns of P are joint eigenfunctions with separating tuples.
    Id and A are resolved in that family. Constant kernels are immaterial
    on centered inputs. -/
theorem covariance [DecidableEq α] (A : α → α → ℚ) (K : κ → α → α → ℚ)
    (P : ι → α → α → ℚ) (w : ι → ℚ) (e : ι → κ → ℚ) (ρ : ℚ)
    (hs : ∀ k x y, K k x y = K k y x)
    (he : ∀ i k x y, ∑ t, K k x t * P i t y = e i k * P i x y)
    (hn : ∀ i j, i ≠ j → ∃ k, e i k ≠ e j k)
    (hid : ∀ x y, (if x=y then 1 else 0) = ∑ i, P i x y)
    (ha : ∀ x y, A x y = ∑ i, w i * P i x y)
    (hb : ∀ i, w i ≤ ρ ∨ ∃ a : ℚ, ∀ x y, P i x y = a)
    (f : α → ℚ) (hf : ∑ x, f x = 0) :
    dot f (act A f) ≤ ρ * dot f f := by
  let u := fun i => act (P i) f
  have e₁ (x : α) : f x = ∑ i, u i x := by
    have h := expand (fun x y => if x=y then 1 else 0) P (fun _ => 1)
      (fun x y => by simpa using hid x y) f x
    simpa [act,u,ite_mul] using h
  have e₂ : act A f = fun x => ∑ i, w i*u i x :=
    funext (expand A P w ha f)
  have ho (i j : ι) (ne : i ≠ j) : dot (u i) (u j) = 0 := by
    obtain ⟨k,hk⟩ := hn i j ne
    exact orth (K k) (hs k) (u i) (u j) _ _
      (act_columns _ _ _ (he i k) f) (act_columns _ _ _ (he j k) f) hk
  have hdiag (i : ι) : 0 ≤ dot f (u i) := by
    rw [project u f e₁ ho]
    exact sum_nonneg (fun x _ => mul_self_nonneg _)
  have total : dot f f = ∑ i, dot f (u i) := by
    have h := dot_expand u (fun _ => 1) f
    simpa only [one_mul,← e₁] using h
  rw [e₂,dot_expand,total,mul_sum]
  apply sum_le_sum
  intro i _
  rcases hb i with h | ⟨a,h⟩
  · exact mul_le_mul_of_nonneg_right h (hdiag i)
  have z (x : α) : u i x = 0 := by simp only [u,act,h,← mul_sum,hf,mul_zero]
  simp [dot,z]

end WildCore.Spectral
#print axioms WildCore.Spectral.covariance

namespace WildCore.Spectral
open Finset
variable {α β ι κ : Type*} [Fintype α] [Fintype ι]

/-- On type space, the inverse of a weighted orthogonal basis matrix
    supplies the two resolutions used by covariance. -/
theorem radial [DecidableEq α] [DecidableEq β]
    (shape : α → α → β) (diag s : β) (W : β → ℚ)
    (u : ι → β → ℚ) (scale : ι → ℚ)
    (K : κ → α → α → ℚ) (e : ι → κ → ℚ) (ρ : ℚ)
    (hd : ∀ x y, shape x y = diag ↔ x = y) (hw : W diag = 1)
    (hu : ∀ i, u i diag = 1)
    (res : ∀ a b, (if b = a then 1 / W a else 0) =
      ∑ i, u i a * (scale i * u i b))
    (hs : ∀ k x y, K k x y = K k y x)
    (he : ∀ i k x y, ∑ t, K k x t * u i (shape t y) = e i k * u i (shape x y))
    (hn : ∀ i j, i ≠ j → ∃ k, e i k ≠ e j k)
    (hb : ∀ i, u i s ≤ ρ ∨ ∀ b, u i b = 1)
    (f : α → ℚ) (hf : ∑ x, f x = 0) :
    dot f (act (fun x y => if shape x y=s then 1/W s else 0) f) ≤ ρ*dot f f := by
  let P := fun i x y => scale i * u i (shape x y)
  refine covariance _ K P (fun i => u i s) e ρ hs ?_ hn ?_ ?_ ?_ f hf
  · intro i k x y
    simp only [P,mul_left_comm _ (scale i),← mul_sum,he]
  · intro x y
    simpa only [hu,one_mul,hw,div_one,hd,P] using res diag (shape x y)
  · intro x y
    exact res s (shape x y)
  · intro i
    rcases hb i with h | h
    · exact Or.inl h
    · exact Or.inr ⟨scale i,fun x y => by simp only [P,h,mul_one]⟩
end WildCore.Spectral
#print axioms WildCore.Spectral.radial

namespace WildCore.Spectral
open Finset
variable {β ι : Type*} [Fintype β] [Fintype ι]

/-- Detailed balance makes different radial eigenvalues orthogonal. -/
theorem balancedOrth (W : β → ℚ) (M : β → β → ℚ)
    (bal : ∀ x y, W x * M x y = W y * M y x) (u v : β → ℚ) (a b : ℚ)
    (hu : ∀ x, act M u x = a*u x) (hv : ∀ x, act M v x = b*v x)
    (hne : a ≠ b) : ∑ x, W x*u x*v x = 0 := by
  have hh : a*(∑ x, W x*u x*v x) = b*(∑ x, W x*u x*v x) := by
    calc
      _ = ∑ x, W x * act M u x * v x := by
        simp only [mul_sum,hu]
        apply sum_congr rfl
        intro x _
        ring
      _ = ∑ x, W x * u x * act M v x := by
        simp only [act,mul_sum,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        rw [← mul_assoc (W y),bal y x]
        ring
      _ = _ := by
        simp only [mul_sum,hv]
        apply sum_congr rfl
        intro x _
        ring
  by_contra hn
  exact hne (mul_right_cancel₀ hn hh)

/-- The weighted projection onto a full orthogonal family is the identity.
    Its complementary projection has zero trace and nonnegative diagonal. -/
theorem resolution [DecidableEq β] (W : β → ℚ) (hw : ∀ x, 0 < W x)
    (u : ι → β → ℚ) (c : ι → ℚ)
    (dim : Fintype.card ι = Fintype.card β)
    (hh : ∀ i j, i ≠ j → ∑ x, W x*u i x*u j x = 0)
    (hc : ∀ i, c i * (∑ x, W x*u i x*u i x) = 1) :
    ∀ a b, (if b = a then 1/W a else 0) = ∑ i, u i a * (c i * u i b) := by
  classical
  let P (x y : β) := ∑ i, u i x * (c i * u i y)
  have project (i : ι) (x : β) : ∑ y, W y*u i y*P x y = u i x := by
    simp only [P,mul_sum]
    rw [sum_comm]
    have factor (j : ι) : (∑ y, W y*u i y*(u j x*(c j*u j y))) =
        u j x*(c j*(∑ y, W y*u i y*u j y)) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro y _
      ring
    simp only [factor]
    rw [sum_eq_single i]
    · rw [hc,mul_one]
    · intro j _ hn
      rw [hh i j (Ne.symm hn),mul_zero,mul_zero]
    · simp
  have square (x : β) : (∑ y, W y*P x y*P x y) = P x x := by
    calc
      _ = ∑ y, ∑ i, u i x * (c i * (W y*u i y*P x y)) := by
        apply sum_congr rfl
        intro y _
        change (W y * P x y) * (∑ i, u i x * (c i * u i y)) = _
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ = P x x := by
        rw [sum_comm]
        simp only [← mul_sum,project]
        rfl
  have trace_eq : (∑ x, W x * P x x) = (Fintype.card β : ℚ) := by
    simp only [P,mul_sum]
    rw [sum_comm]
    have row (i : ι) : (∑ x, W x*(u i x*(c i*u i x))) = 1 := by
      rw [← hc i,mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    simp [row,dim]
  let D (x y : β) := (if y = x then 1/W x else 0) - P x y
  have deficit (x : β) : (∑ y, W y*(D x y)^2) = 1/W x - P x x := by
    have nz := ne_of_gt (hw x)
    have row (y : β) : W y*(D x y)^2 = W y*P x y*P x y +
        (if y = x then 1/W x - 2*P x x else 0) := by
      by_cases eq : y = x
      · subst y
        simp only [D,if_true]
        have hx : W x*(1/W x) = 1 := by simp [nz]
        calc
          _ = W x*P x x*P x x + (W x*(1/W x))*(1/W x - 2*P x x) := by ring
          _ = _ := by rw [hx,one_mul]
      · simp only [D,if_neg eq]
        ring
    simp only [row,sum_add_distrib,square,sum_ite_eq',mem_univ,if_true]
    ring
  have nonneg (x y : β) : 0 ≤ W y*(D x y)^2 :=
    mul_nonneg (hw y).le (sq_nonneg _)
  have total : (∑ x, W x * ∑ y, W y*(D x y)^2) = 0 := by
    have cancel (x : β) : W x*(1/W x) = 1 := by simp [ne_of_gt (hw x)]
    simp only [deficit,mul_sub,cancel,sum_sub_distrib,trace_eq]
    simp
  intro x y
  have hx := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (hw i).le (sum_nonneg (fun j _ => nonneg i j)))).mp total x (mem_univ x)
  have hy := (sum_eq_zero_iff_of_nonneg (fun j _ => nonneg x j)).mp
    ((mul_eq_zero.mp hx).resolve_left (ne_of_gt (hw x))) y (mem_univ y)
  have hz := (mul_eq_zero.mp hy).resolve_left (ne_of_gt (hw y))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
end WildCore.Spectral
#print axioms WildCore.Spectral.resolution

namespace WildCore.Spectral
open Finset
variable {α β ι κ : Type*} [Fintype α] [Fintype β] [Fintype ι]

/-- Pass from switch counts on the types to covariance on the objects. -/
theorem fromSwitchCounts [DecidableEq α] [DecidableEq β]
    (shape : α → α → β) (diag s : β) (W : β → ℚ)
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
    (hb : ∀ i, u i s ≤ ρ ∨ ∀ b, u i b = 1)
    (f : α → ℚ) (hf : ∑ x, f x = 0) :
    dot f (act (fun x y => if shape x y=s then 1/W s else 0) f) ≤ ρ*dot f f := by
  let c i := (∑ x, W x*u i x*u i x)⁻¹
  refine radial shape diag s W u c K e ρ hd hw hu ?_ hs ?_ hn hb f hf
  · refine resolution W hp u c dim ?_ ?_
    · intro i j h
      obtain ⟨k,hk⟩ := hn i j h
      exact balancedOrth W (M k) (bal k) _ _ _ _ (ev i k) (ev j k) hk
    · intro i
      have hpos : 0 < ∑ x, W x*u i x*u i x := by
        apply sum_pos'
        · intro x _
          rw [mul_assoc]
          exact mul_nonneg (hp x).le (mul_self_nonneg _)
        · exact ⟨diag,mem_univ _,by simp [hu,hw]⟩
      exact inv_mul_cancel₀ (ne_of_gt hpos)
  · intro i k x y
    rw [← ev i k (shape x y)]
    simp only [act,counts,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
end WildCore.Spectral
#print axioms WildCore.Spectral.fromSwitchCounts
