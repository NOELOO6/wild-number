import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

namespace WildPlantedRoot
open Finset

/-- Failed rooted colors occupy distinct rows. Summing the bridge-tip counts
in those rows counts every failed exchange exactly once. -/
theorem rooted_failures_by_row {D X V : Type*} [DecidableEq D] [DecidableEq X]
    [DecidableEq V] (colors : Finset D) (mate : D → X) (injective : Function.Injective mate)
    (bad : D → Finset V) :
    (colors.biUnion (fun c => (bad c).image (fun v => (mate c,v)))).card =
      ∑ c ∈ colors, (bad c).card := by
  classical
  have disj : colors.toSet.PairwiseDisjoint (fun c => (bad c).image (fun v => (mate c,v))) := by
    intro a ha b hb hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    obtain ⟨w,_,eq⟩ := mem_image.mp hq
    exact hne (injective (congrArg Prod.fst eq).symm)
  rw [card_biUnion disj]
  apply sum_congr rfl
  intro i hi
  exact card_image_of_injective _ (fun a b eq => congrArg Prod.snd eq)

/-- One more disconnected color restricts each row by the union of the
intrinsic exterior bridge tips and the opposing component's bridge tips.
The formula counts simultaneous repairs exactly. -/
theorem common_column_count {X V : Type*} [DecidableEq X] [DecidableEq V]
    (tips : Finset X) (outside : Finset V) (intrinsic : X → Finset V)
    (opposing : Finset V) (bridge : X → Bool) :
    ((tips ×ˢ outside).filter (fun uv =>
       uv.2 ∉ intrinsic uv.1 ∧ (bridge uv.1 = false ∨ uv.2 ∉ opposing))).card =
     ∑ u ∈ tips, (outside.filter (fun v =>
       v ∉ intrinsic u ∧ (bridge u = false ∨ v ∉ opposing))).card := by
  classical
  let good (u : X) := outside.filter (fun v =>
    v ∉ intrinsic u ∧ (bridge u = false ∨ v ∉ opposing))
  have eq : (tips ×ˢ outside).filter (fun uv =>
       uv.2 ∉ intrinsic uv.1 ∧ (bridge uv.1 = false ∨ uv.2 ∉ opposing)) =
      tips.biUnion (fun u => (good u).image (fun v => (u,v))) := by
    ext p
    rcases p with ⟨u,v⟩
    simp [good, and_assoc]
  rw [eq]
  exact rooted_failures_by_row tips id Function.injective_id good

theorem neighbor_budget (f : ℕ) (limit : f ≤ 3) :
    (45+f)+23*(3-f) = 114-22*f := by omega

/-- The nonintrinsic root component is the unique large component. Its other
components are ordinary pairs of triples once the specified cuts are absent. -/
theorem exterior_pairs (r b : ℕ) (rp : 0 < r) (ro : r % 2 = 1) (r1 : r ≠ 1)
    (rl : ¬ (3 ≤ r ∧ r ≤ 8)) (bp : 0 < b) (be : b % 2 = 0)
    (bl : ¬ (3 ≤ b ∧ b ≤ 8)) (size : r+b ≤ 17) :
    9 ≤ r ∧ b = 2 := by omega

theorem host_fraction :
    10000*1147891341480232377383 > 918*12497759808709175000000 := by decide

/-- In a graph without a four-vertex path or a claw, every two-edge
path is a whole connected component. If triangles are also excluded,
its endpoints are not joined. -/
theorem wedge_is_component {V : Type*} (r : V → V → Prop) (symm : Symmetric r)
    (noPath : ∀ w x y z, r w x → r x y → r y z → w=y ∨ w=z ∨ x=z)
    (noClaw : ∀ x a b c, r x a → r x b → r x c → a=b ∨ a=c ∨ b=c)
    (noTriangle : ∀ a b c, r a b → r b c → ¬ r c a)
    (a b c : V) (ab : r a b) (bc : r b c) (ac : a ≠ c) :
    (∀ z, Relation.ReflTransGen r b z → z=a ∨ z=b ∨ z=c) ∧ ¬ r c a := by
  refine ⟨?_,noTriangle a b c ab bc⟩
  intro z walk
  induction walk with
  | refl => exact Or.inr (Or.inl rfl)
  | tail last step ih =>
    rcases ih with rfl | rfl | rfl
    · rcases noPath _ _ _ _ (symm bc) (symm ab) step with h | h | h
      · exact False.elim (ac h.symm)
      · exact Or.inr (Or.inr h.symm)
      · exact Or.inr (Or.inl h.symm)
    · rcases noClaw _ _ _ _ (symm ab) bc step with h | h | h
      · exact False.elim (ac h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h.symm)
    · rcases noPath _ _ _ _ ab bc step with h | h | h
      · exact False.elim (ac h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)

theorem path_fraction :
    10000*31567362638737461976981 > 616*512408152157076175000000 := by decide

theorem matching_fraction :
    1000000*396983314766967071384653 > 3752*105787489477589920000000000 := by decide

/-- If incident distinct edges and three disjoint edges are both excluded,
there are at most two obstruction pairs in total. -/
theorem at_most_two_pairs {V : Type*} (edges : Finset (Finset V))
    (apart : ∀ a ∈ edges, ∀ b ∈ edges, a ≠ b → Disjoint a b)
    (three : ∀ a ∈ edges, ∀ b ∈ edges, ∀ c ∈ edges, a ≠ b → a ≠ c → b ≠ c →
      ¬ (Disjoint a b ∧ Disjoint a c ∧ Disjoint b c)) : edges.card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  exact three a ha b hb c hc hab hac hbc
    ⟨apart a ha b hb hab, apart a ha c hc hac, apart b hb c hc hbc⟩

#print axioms at_most_two_pairs
#print axioms matching_fraction
#print axioms rooted_failures_by_row
#print axioms common_column_count
#print axioms neighbor_budget
#print axioms exterior_pairs
#print axioms host_fraction
#print axioms wedge_is_component
#print axioms path_fraction
end WildPlantedRoot
