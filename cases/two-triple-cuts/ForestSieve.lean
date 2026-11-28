import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

namespace WildSieve.ForestSieve
open Finset

variable {α : Type*} [DecidableEq α]

/-- Faces avoid every member of a fixed family of forbidden edge sets. -/
def Safe (bad : Finset (Finset α)) (s : Finset α) : Prop :=
  ∀ b ∈ bad, ¬ b ⊆ s

noncomputable def faces (bad : Finset (Finset α)) (ground : Finset α) (i : Nat) :
    Finset (Finset α) := by
  classical
  exact (ground.powersetCard i).filter (Safe bad)

private theorem safe_insert {bad : Finset (Finset α)} {x : α} {s : Finset α}
    (hx : ∀ b ∈ bad, x ∉ b) : Safe bad (insert x s) ↔ Safe bad s := by
  constructor
  · intro h b hb inc
    exact h b hb (inc.trans (subset_insert x s))
  · intro h b hb inc
    apply h b hb
    intro y hy
    rcases mem_insert.mp (inc hy) with hxy | hys
    · subst y
      exact False.elim (hx b hb hy)
    · exact hys

theorem cone_count (bad : Finset (Finset α)) (g : Finset α) (x : α) (i : Nat)
    (absent : x ∉ g) (apex : ∀ b ∈ bad, x ∉ b) :
    (faces bad (insert x g) (i+1)).card =
      (faces bad g (i+1)).card + (faces bad g i).card := by
  classical
  have union_eq : faces bad (insert x g) (i+1) =
      faces bad g (i+1) ∪ (faces bad g i).image (insert x) := by
    unfold faces
    rw [powersetCard_succ_insert absent, filter_union, filter_image]
    simp only [Function.comp_def, safe_insert apex]
  have sub : ∀ {u : Finset α} {j : Nat}, u ∈ faces bad g j → u ⊆ g := by
    intro u j hu
    exact (mem_powersetCard.mp (mem_filter.mp hu).1).1
  have dis : Disjoint (faces bad g (i+1)) ((faces bad g i).image (insert x)) := by
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨v, _, rfl⟩ := mem_image.mp hv
    exact absent (sub hu (mem_insert_self x v))
  rw [union_eq, card_union_of_disjoint dis, card_image_of_injOn]
  intro a ha b hb eq
  have na : x ∉ a := fun h => absent (sub ha h)
  have nb : x ∉ b := fun h => absent (sub hb h)
  simpa [erase_insert na, erase_insert nb] using congrArg (fun s : Finset α => s.erase x) eq

/-- Alternating sums in order of face size. -/
def trunc (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | k+1 => trunc f k + (-1)^(k+1)*f (k+1)

/-- For a nonempty graph the largest edge belongs to no broken circuit.
    Taking it as the apex gives the exact truncation error, of alternating sign. -/
theorem cone_trunc (bad : Finset (Finset α)) (g : Finset α) (x : α) (k : Nat)
    (absent : x ∉ g) (apex : ∀ b ∈ bad, x ∉ b) :
    trunc (fun i => ((faces bad (insert x g) i).card : Int)) k =
      (-1)^k * ((faces bad g k).card : Int) := by
  induction k with
  | zero => simp [trunc, faces]
  | succ k ih =>
      rw [trunc, ih, cone_count bad g x k absent apex, Nat.cast_add, pow_succ]
      ring

#print axioms cone_count
#print axioms cone_trunc

variable [LinearOrder α]

/-- Delete the largest edge of each nonempty circuit. -/
noncomputable def broken (circuits : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact circuits.biUnion (fun c => if h : c.Nonempty then {c.erase (c.max' h)} else ∅)

private theorem largest_free {edges : Finset α} (nonempty : edges.Nonempty)
    {circuits : Finset (Finset α)} (contained : ∀ c ∈ circuits, c ⊆ edges) :
    ∀ b ∈ broken circuits, edges.max' nonempty ∉ b := by
  classical
  intro b hb
  obtain ⟨c,hc,mem⟩ := mem_biUnion.mp (show b ∈ circuits.biUnion
    (fun c => if h : c.Nonempty then {c.erase (c.max' h)} else ∅) from hb)
  by_cases ne : c.Nonempty
  · simp only [dif_pos ne,mem_singleton] at mem
    subst b
    intro hit
    obtain ⟨diff,inside⟩ := mem_erase.mp hit
    apply diff
    exact le_antisymm (le_max' c _ inside)
      (le_max' edges _ (contained c hc (max'_mem c ne)))
  · simp [ne] at mem

/-- Alternating truncations of the broken-circuit face numbers on any nonempty edge set. -/
theorem broken_truncations {edges : Finset α} (nonempty : edges.Nonempty)
    (circuits : Finset (Finset α)) (contained : ∀ c ∈ circuits, c ⊆ edges) (d : Nat) :
    let f := fun i => ((faces (broken circuits) edges i).card : Int)
    trunc f (2*d+1) ≤ 0 ∧ 0 ≤ trunc f (2*d) := by
  classical
  dsimp only
  let x := edges.max' nonempty
  have hx : x ∈ edges := max'_mem _ _
  have exactSum (k : Nat) := cone_trunc (broken circuits) (edges.erase x) x k
    (not_mem_erase x edges) (largest_free nonempty contained)
  simp only [insert_erase hx] at exactSum
  rw [exactSum,exactSum]
  simp [pow_succ,pow_mul]

#print axioms broken_truncations
end WildSieve.ForestSieve
