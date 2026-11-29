import SingleMean

namespace WildSieve.MeanSides
open WildExact
private def stops : List Nat :=
  [825,946,1033,1100,1153,1196,1232,1262,1288,1310,1329,1345,1359,1371,1382,
   1391,1399,1406,1412,1417,1422,1427,1432,1437,1442,1447,1452,1457,1462,1468,
   1474,1480,1486,1493,1500,1507,1515,1523,1532,1542,1552,1563,1575,1588,1603,
   1620,1639,1661,1686,1716,1740]

set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem all_bands : LeafMomentBudget.checkBands (singlePass 61 20 1740) 1740 580 stops=true := by native_decide

theorem exact_K61_K62 : (∀ g : Coloring 61 61,Exact g 41) ∧ (∀ g : Coloring 62 61,Exact g 41) := by
  apply exact_pair (n:=61) (by decide)
  intro g
  exact single_from_mean (t:=20) (W:=1740) g (by decide) (by decide) (by decide) (by decide) 0
    (by decide) (by decide) stops all_bands

#print axioms exact_K61_K62
end WildSieve.MeanSides
