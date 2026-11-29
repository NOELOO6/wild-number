import MeanExact

namespace WildSieve.MeanSides
open Finset WildExact
local instance (priority := 2000) {n : Nat} : DecidableEq (Fin n) := (inferInstance : LinearOrder (Fin n)).toDecidableEq

private def stops : List Nat :=
  [623,722,792,843,882,913,937,956,972,987,1001,1015,1028,1041,1054,
   1067,1080,1093,1106,1119,1133,1148,1164,1181,1199,1219,1225]

set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem all_bands : LeafMomentBudget.checkBands (pass 53 17 1225) 1225 409 stops=true := by native_decide

theorem exact_K53_K54 : (∀ g : Coloring 53 53,Exact g 36) ∧ (∀ g : Coloring 54 53,Exact g 36) := by
  apply exact_pair (n:=53) (by decide)
  intro g
  let r := Fin.last 53
  let B : Finset (Fin 54) := {r,0,1}
  have rb : r∈B := mem_insert_self ..
  have bs : B.card=3 := by decide
  have ws : Bᶜ.card=3*17 := by rw [card_compl,Fintype.card_fin,bs]
  let F := coloringFactor (augment (by decide : 53%2=1) g)
  have rain : Rainbow F B := fun c => by
    have h := ends_bound (F.invol c) B
    change (lowerEnds (F.f c) B).card≤1; omega
  obtain ⟨L,p,host⟩ := common_from_mean (W:=1225) F B r rb rain (by decide) (by decide) ws (by decide)
    (by decide) stops all_bands
  exact LeafGraph.upper g (by decide) B rb bs 17 ws L p host

#print axioms exact_K53_K54
end WildSieve.MeanSides
