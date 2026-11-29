import MeanPrices

namespace WildSieve.MeanSides
open Finset WildExact LeafSieve MomentBounds PartitionMoments
variable {n : Nat}
local notation "V" => Fin (n+1)
local notation "C" => Fin n
local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) := (inferInstance : LinearOrder (Fin m)).toDecidableEq

def weighted (t : Nat) (v : Nat → Nat) := 2*(∑ j∈SingleLeaf.middle t,v j)+v (t-1)

def pass (n t W a b : Nat) :=
  let cap := LeafMomentBudget.policy (n+1) W a b
  decide ((5*weighted t (levelPrice n t W a b) : Int)<96*(integerBounds cap 0 t 5).1)

private theorem sum_levels {Z : Type} [Fintype Z] [DecidableEq Z] (bad : Nat → Blocks Z)
    (J : Finset Nat) (v : Finset Z → Nat) : (∑ i : Events J bad,v (scope i))=∑ j∈J,∑ X∈bad j,v X := by
  rw [Fintype.sum_sigma,←sum_attach J]
  apply sum_congr rfl
  intro j _
  exact sum_attach (bad j.val) v

theorem common_from_mean {t W : Nat} (F : Factor V C) (B : Finset V) (r : V) (rb : r∈B)
    (rain : Rainbow F B) (odd : n%2=1) (depth : 5≤t) (ws : Bᶜ.card=3*t) (few : n-3*t<3)
    (weight : W=RootLabelRegions.labelHigh (n+1) (3*t)) (ends : List Nat)
    (checked : LeafMomentBudget.checkBands (pass n t W) W ((W+2)/3) ends=true) :
    ∃ (L : Layout (univ : Finset (Free B))) (p : Free B),∀ j,0<j → j<t →
      ∀ X∈ordinaryScopes F B r j,L∈sealEvent X → p∈X := by
  classical
  let bad := ordinaryScopes F B r
  let H := bad 1
  let A := FilteredCuts.layouts H ∅ (univ : Finset (Free B))
  let cost (X : Finset (Free B)) := (A∩sealEvent X).card
  let actual j := ∑ X∈bad j,cost X
  have total : Fintype.card (Free B)=3*t := (Fintype.card_coe Bᶜ).trans ws
  obtain ⟨a,b,am,_,done,range⟩ := LeafMomentBudget.select_policy F B r rb odd ws few weight (pass n t W) ends checked
  let cap := LeafMomentBudget.policy (n+1) W a b
  let bill := levelPrice n t W a b
  have per (j) (jt : j≤t) : 576*actual j≤bill j := level_bound F B r rb rain t W a b ws am range j jt
  have h := five_lower H cap range t univ (by simpa using total) depth
  rw [MomentBounds.avoiding_card] at h
  change (integerBounds cap 0 t 5).1≤120*(A.card : Int) at h
  have check : (5*weighted t bill : Int)<96*(integerBounds cap 0 t 5).1 := of_decide_eq_true done
  have mid := sum_le_sum (s:=SingleLeaf.middle t) (fun j hj => per j (by have := mem_range.mp (mem_filter.mp hj).1; omega))
  rw [←mul_sum] at mid
  have last := per (t-1) (Nat.sub_le ..)
  have w : 576*weighted t actual≤weighted t bill := by unfold weighted; omega
  have nat : weighted t actual<4*A.card := by omega
  apply host_from_counts t (by omega) total bad (SingleLeaf.scope_size F B r)
  change 2*(∑ i : Events (SingleLeaf.middle t) bad,cost (scope i))+
    (∑ i : Events {t-1} bad,cost (scope i))<4*A.card
  simpa only [sum_levels,sum_singleton,weighted,actual] using nat

end WildSieve.MeanSides
