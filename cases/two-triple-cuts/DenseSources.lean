import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

namespace WildDenseSources

def ends (es : List (Nat × Nat)) := es.flatMap fun (a,b) => [a,b]
private def isEven (n : Nat) := n % 2 == 0

private theorem ends_length (es : List (Nat × Nat)) : (ends es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (ends es).length + 1 + 1 = 2 * (es.length + 1)
    omega

private theorem even_count (k : Nat) : (List.range (2*k)).countP isEven = k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega, List.range_succ, List.range_succ]
    simp [List.countP_append, isEven, ih, Nat.add_mod]

private theorem paired_count (es : List (Nat × Nat))
    (same : ∀ e ∈ es, isEven e.1 = isEven e.2) : 2 ∣ (ends es).countP isEven := by
  induction es with
  | nil => exact ⟨0,rfl⟩
  | cons e es ih =>
    have h := same e (List.mem_cons_self ..)
    obtain ⟨k,hk⟩ := ih (fun f hf => same f (List.mem_cons_of_mem _ hf))
    change 2 ∣ (e.1 :: e.2 :: ends es).countP isEven
    simp only [List.countP_cons, h, hk]
    split <;> omega

/-- A perfect matching by moves of distance two on an n-cycle forces 4 ∣ n. -/
theorem four_dvd_cycle (n : Nat) (es : List (Nat × Nat))
    (cover : (ends es).Perm (List.range n))
    (steps : ∀ e ∈ es, (e.1+2)%n = e.2 ∨ (e.2+2)%n = e.1) : 4 ∣ n := by
  have hn : 2 * es.length = n := by simpa [ends_length] using cover.length_eq
  have two : 2 ∣ n := ⟨es.length, hn.symm⟩
  have parity (a b : Nat) (h : (a+2)%n = b) : isEven a = isEven b := by
    have h' := congrArg (· % 2) h
    simp only [Nat.mod_mod_of_dvd _ two] at h'
    unfold isEven
    congr 1
    omega
  have h := paired_count es (fun e he => (steps e he).elim (parity _ _) (fun h => (parity _ _ h).symm))
  have eq := (cover.filter isEven).length_eq
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, ← hn, even_count] at eq
  omega

/-- If every vertex belongs to a triply labeled triple and no triple has
two labels, the number of distinct rooted triples is at most 1241. -/
theorem dense_threshold (single steiner m : Nat) (labels : single+3*steiner=1275)
    (distinct : m=single+steiner) (covered : 51≤3*steiner) : m≤1241 := by omega

theorem block_design_threshold (three five distinct : Nat)
    (pairs : 3*three+10*five=1275) (covered : 51≤3*three)
    (count : distinct+2*three=1275) : distinct≤1225 := by omega

theorem many_zero_dual (m h₂ h₃ good : Nat) (defect : m+h₂+2*h₃=1275)
    (twoCycles : h₂≤good) (cleanVertices : 51≤good+3*(h₂+h₃)) :
    (1250≤m → 6≤good) ∧ (1261≤m → 12≤good) ∧ (m=1275 → 51≤good) := by omega

#print axioms many_zero_dual
#print axioms block_design_threshold
#print axioms four_dvd_cycle
#print axioms dense_threshold
end WildDenseSources
