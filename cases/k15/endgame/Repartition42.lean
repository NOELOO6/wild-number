import Balance42
namespace Repartition42
open Parity40
set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-- Exceptional G with no mixed edges and two SS edges. -/
def twoSolid : Array Row := Id.run do
  let mut out := #[]
  for a in edges.filter (· < 32) do
    for b in edges.filter (· < 32) do
      if b ≤ a || a &&& b != 0 then continue
      for t in oddTriples do
        if t ≥ 32 && (a+b) &&& t == 0 then
          out := add out 6 0 #[a,b] #[t]
  return out

def options := (Parity41.ordinary.filter fun r => r.unit != 65536 &&
    (r.unit == 1) == (r.resources &&& 15 != 0)) ++
    Parity41.exceptionalD ++ Parity41.exceptionalG ++ twoSolid
def index := rowIndex options

def triples : Array (Array Nat) := #[#[21,42,448],#[21,138,352],#[26,37,448]]
theorem partitions : triples.all (fun ts => ts.size == 3 && ts.all (fun t => meet t 511 == 3) &&
    ts.foldl (· ||| ·) 0 == 511) = true := by native_decide
def tests := triples.map fun ts => ts.map Repartition41.cut
def trial (q : UInt64) := Repartition41.checkFor index #[] tests 0 15
  (((1:UInt64) <<< 45)-1) (((1:UInt64) <<< 40)-1) q []

theorem repaired : trial 0x20600124 = true ∧ trial 0x1110500124 = true ∧
    trial 0x2200400124 = true ∧ trial 0x201500124 = true := by native_decide
end Repartition42
#print axioms Repartition42.repaired
