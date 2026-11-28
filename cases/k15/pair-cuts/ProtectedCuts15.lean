import NineOrdinary15

namespace ProtectedCuts15
open Endgame
set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-- The second price is paid once, in the designated color. -/
def rules : List (Rule × Int) := [
  (⟨0,#[1,1,1,1],40,2,#[0,-1,-1,0,0,5,-1,0,0,5,0,0,0,0,0,4]⟩,6),
  (⟨3,#[3,2,0,0],89,2,#[0,-2,-2,0,0,10,-3,-2,0,10,-2,0,0,0,0,12]⟩,14),
  (⟨1,#[0,1,0,0],26,1,#[0,0,0,1,0,2,0,2,0,3,1,0,0,0,0,0]⟩,1),
  (⟨4,#[0,0,2,3],62,3,#[0,0,0,2,0,12,0,2,0,12,2,0,-2,0,0,4]⟩,12),
  (⟨1,#[1,0,0,0],34,2,#[0,-1,-1,0,0,4,-1,-1,0,4,-1,0,0,0,0,4]⟩,5),
  (⟨3,#[0,1,2,0],56,1,#[0,0,0,1,0,5,0,1,0,5,1,0,0,0,0,0]⟩,5),
  (⟨4,#[1,0,2,0],66,6,#[0,-3,-3,2,0,27,-1,4,0,27,4,0,2,0,0,8]⟩,30)]

def permitted (m : Teams.Matching) :=
  !closedAt m (1 ||| ordinaryA) && !closedAt m (1 ||| ordinaryB) &&
    decide ((m.filter fun e => (e &&& ordinaryA) != 0 && (e &&& ordinaryB) != 0).length ≤ 1)

def test (r : Rule) (bonus : Int) (p : Pairing) :=
  let m := edgeSet p
  let s := ((1 <<< r.size)-1) <<< 7
  let price := (p.map fun (x,y) => priceFor r x y).sum + r.price[15]!
  let bill := fun xs => ((r.denominator*weighted r s xs : Nat) : Int)
  (m.filter (fun e => (e &&& zone) == e)).length > 2 ||
    (decide (bill (NineOrdinary15.marks m) ≤ price) &&
    (!permitted m || decide (bill (blocked m ordinaryA ordinaryB) ≤ price+bonus)))

theorem matching_bounds : rules.all (fun (r,b) =>
    (rows r.size).all (test r b) &&
    decide (NineOrdinary15.priceTotal r+b < ((r.denominator*(r.limit+1) : Nat) : Int))) = true := by
  native_decide

def excludes (r : Rule) (b : Array Nat) := (List.range 512).any fun s =>
  number s == r.size && decide (r.limit < (b.toList.map fun t => r.w[number (t &&& s)]!).sum)

theorem no_small_blocker : NineOrdinary15.small.all (fun b =>
    rules.any (fun (r,_) => excludes r b)) = true := by native_decide

#print axioms matching_bounds
#print axioms no_small_blocker
end ProtectedCuts15
