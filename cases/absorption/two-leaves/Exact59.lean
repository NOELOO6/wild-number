import LeafMomentBudget

namespace WildSieve.LeafMomentBudget
open Finset WildExact
local instance (priority := 2000) {n : Nat} : DecidableEq (Fin n) := (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- Consecutive inclusive upper endpoints for the number of distinct
    rooted triples among the 57 free vertices. -/
private def stops : List Nat :=
  [851,918,970,1011,1045,1074,1098,1118,1136,1153,1168,1181,1192,1202,
   1211,1219,1226,1232,1237,1242,1246,1250,1254,1258,1262,1266,1270,1274,
   1278,1282,1286,1290,1294,1299,1304,1309,1314,1319,1324,1330,1336,1342,
   1348,1355,1362,1369,1377,1385,1393,1402,1411,1421,1432,1444,1456,1469,
   1483,1498,1515,1534,1540]

set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem all_bands : bands 59 19 1540 514 stops=true := by decide

theorem exact_K59_K60 : (∀ g : Coloring 59 59,Exact g 40) ∧ (∀ g : Coloring 60 59,Exact g 40) := by
  apply exact_pair (n:=59) (by decide)
  intro g
  let r := Fin.last 59
  let B : Finset (Fin 60) := {r,0,1}
  have rb : r∈B := mem_insert_self ..
  have bs : B.card=3 := by decide
  have ws : Bᶜ.card=3*19 := by rw [card_compl,Fintype.card_fin,bs]
  exact prescribed g (by decide) (t:=19) (by decide) (by decide) B rb bs ws 1540 (by decide) stops all_bands

#print axioms exact_K59_K60
end WildSieve.LeafMomentBudget
