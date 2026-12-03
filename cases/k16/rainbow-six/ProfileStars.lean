import WinningProfiles
import TwoStars

namespace WildProfileStars
open RainbowSix TwoStars WildWinningProfiles
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Count a matching edge in the five cells used in Score39.kinds:
    root–A, root–B, internal A, A–B, internal B. -/
def role (d r a : Nat) :=
  if d &&& r != 0 then (if d &&& a != 0 then 0 else 1)
  else if d &&& a == d then 2 else if d &&& a != 0 then 3 else 4

def weight (d e r a : Nat) := Id.run do
  let row := (ran 5).map (fun i =>
    (if role d r a == i then 1 else 0) + (if role e r a == i then 1 else 0))
  let kind := Score39.kinds.toList.idxOf row
  let j := Score39.doubleTypes.toList.idxOf kind
  return 5^j

def weightTable := splits.map fun (r,a) =>
  masks.flatMap fun d => masks.map fun e => weight d e r a

def table : ByteArray := Id.run do
  let mut t := ByteArray.mk (Array.replicate 390625 0)
  for k in certificate do t := t.set! k 1
  return t

def provenWin (colors : Array Nat) : Bool := Id.run do
  let mut first := Array.replicate 15 21
  let mut ds := #[]
  for i in [:colors.size] do
    let c := colors[i]!
    let a := first[c]!
    if a == 22 then return false
    if a < 21 then
      ds := ds.push (21*a+i)
      first := first.set! c 22
    else first := first.set! c i
  return wins ds || weightTable.any fun w =>
    let k := ds.foldl (fun u i => u + w[i]!) 0
    table[k]?.getD 0 == 1

theorem dual_pairs_after_profiles : dualPairsWith provenWin 3 = (174,438,true) := by native_decide
#print axioms dual_pairs_after_profiles
end WildProfileStars
