import TwoStars

namespace WildSingleShape
open RainbowSix TwoStars

/-- Classify a proper coloring of six vertices with exactly two repeated
colors. A third occurrence of a color or a different palette size returns
none. Edge indices are in increasing lexicographic order. -/
def classify (F : Array Nat) : Option Nat := Id.run do
  let mut byColor : Array (Array Nat) := Array.replicate 15 #[]
  for ((i,j),e) in pp.zipIdx do
    let c := F[e]!
    byColor := byColor.modify c (·.push (bit i ||| bit j))
  if byColor.any (fun s => s.size > 2) then return none
  let twice := byColor.filter (fun s => s.size == 2)
  if twice.size != 2 then return none
  let a := twice[0]!
  let b := twice[1]!
  let intersection := (a[0]! ||| a[1]!) &&& (b[0]! ||| b[1]!)
  let n := ((ran 6).filter intersection.testBit).size
  return some (if n == 4 then 0 else if n == 3 then 1 else
    if (a ++ b).contains intersection then 2 else 3)

theorem normalized : (ran 4).map (fun k => classify (base k)) =
    #[some 0,some 1,some 2,some 3] := by native_decide

def permitted (mask : Nat) (F : Array Nat) :=
  cuts.all fun cut => (classify (cut.map (F[·]!))).all mask.testBit

def allowedDual (k mask : Nat) := Id.run do
  let (_,_,fixed) := info k
  return (dual k).filter fun s =>
    permitted mask (fixed.map (fun c => if c < 15 then c else starGet s (c-15)))

def restrictedDual (k : Nat) := allowedDual k (bit k)

theorem remaining_duals : (#[1,2,3] : Array Nat).map (fun k => (restrictedDual k).size) =
    #[272,0,2] := by native_decide

theorem two_paths_duals_conflict : let ss := restrictedDual 3
    ss.size == 2 && (ran 6).any (fun i => starGet ss[0]! i == starGet ss[1]! i) := by
  native_decide

theorem mixed_dual_counts : ([(1,6),(2,6),(1,10),(3,10),(2,12),(3,12),(1,14),(2,14),(3,14)] :
    List (Nat × Nat)).map (fun (shape,mask) => (allowedDual shape mask).size) =
    [332,40,380,74,12,14,440,52,86] := by native_decide

#print axioms mixed_dual_counts
#print axioms remaining_duals
#print axioms two_paths_duals_conflict
end WildSingleShape
