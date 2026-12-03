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
