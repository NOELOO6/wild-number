import SingleMomentBudget

namespace WildSieve.SingleLeaf
open WildExact
local instance (priority := 2000) {n : Nat} : DecidableEq (Fin n) := (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- Inclusive upper endpoints of consecutive bands covering all possible
    numbers of distinct forbidden triples on the 66 free vertices. -/
private def stops : List Nat :=
  [1084,1143,1189,1225,1253,1277,1299,1319,1337,1353,1368,1381,1393,
   1404,1415,1426,1436,1446,1456,1466,1476,1485,1494,1503,1511,1519,
   1527,1535,1543,1551,1559,1567,1575,1583,1591,1599,1607,1614,1621,
   1628,1635,1642,1649,1656,1663,1670,1677,1684,1691,1698,1705,1712,
   1719,1726,1733,1740,1747,1754,1762,1771,1782,1795,1810,1828,1850,
   1876,1908,1947,1996,2059,2112]

set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem all_bands : LeafMomentBudget.checkBands (momentCheck 67 22 2112) 2112 704 stops=true := by decide

theorem exact_K67_K68 : (∀ g : Coloring 67 67,Exact g 45) ∧ (∀ g : Coloring 68 67,Exact g 45) := by
  apply exact_pair (n:=67) (by decide)
  intro g
  exact prescribed_moments (t:=22) (W:=2112) g (by decide) (by decide) (by decide) (by decide) 0 (by decide)
    (by decide) stops all_bands

#print axioms exact_K67_K68
end WildSieve.SingleLeaf
