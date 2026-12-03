import TwoCenters40
import Std.Data.HashSet
namespace WildFrameOrbits
open WildTwoCenters
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def representativeData := include_str "two-centers-frames.txt"
def representatives : Array (Array Nat) := ((representativeData.trim.splitOn "\n").map
  (fun line => ((line.splitOn " ").map (fun s => s.toNat!)).toArray)).toArray

def permutations : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (permutations n).flatMap (fun p => (List.range (n+1)).map
    (fun i => p.take i ++ [n+1] ++ p.drop i))

def edgeMap (perm : List Nat) := edges.map (fun e =>
  edges.toList.idxOf ((BlockCatalogue.points e).foldl (fun m i => m ||| bit ((0::perm)[i]!)) 0))
def pairMap (e : Array Nat) (p : Nat) :=
  let i := e[p/22]!
  let j := e[p%22]!
  22 * min i j + max i j

def keyOf (ds : Array Nat) := ds.foldl (fun s d => s ||| bit d) 0
def orbit : Std.HashSet Nat := Id.run do
  let mut hs : Std.HashSet Nat := {}
  for p in permutations 6 do
    let e := edgeMap p
    for ds in representatives do hs := hs.insert (keyOf (ds.map (pairMap e)))
  return hs

def starts (ds : Array Nat) := (ran splits.size).filter (fun k =>
  target.contains (ds.foldl (fun s p => s+weight[p]![k]!) 0))

theorem coverage : representatives.size = 20 ∧ representatives.all (fun ds =>
    (starts ds).size == 2) = true ∧ narrow.all (fun r => (frames r).all (fun f =>
    (starts f.ds).size < 2 || orbit.contains (keyOf f.ds))) = true := by native_decide
end WildFrameOrbits
