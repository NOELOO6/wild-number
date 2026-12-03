import Parity41

namespace Repartition41
open Parity40
set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-- Erasing the fictitious root partner yields the three marked triples
    of a color with the root edge and an opposite internal edge. -/
def exceptionalH := Parity41.exceptionalD.map fun r =>
  { r with resources := r.resources &&& (~~~511) }

def options := (Parity41.ordinary.filter fun r =>
    (r.unit == 1) == (r.resources &&& 15 != 0)) ++ exceptionalH ++ Parity41.exceptionalG

def index := rowIndex options

def triples : Array (Array Nat) := #[
  #[41,70,400], #[112,137,262], #[44,131,336],
  #[76,176,259], #[21,42,448], #[21,74,416]]

theorem partitions : triples.all (fun ts =>
    ts.size == 3 && ts.all (fun t => meet t 511 == 3) &&
    ts.foldl (· ||| ·) 0 == 511) = true := by native_decide

structure Cut where
  verts : UInt64
  inside : UInt64
  crossing : UInt64

def cut (t : Nat) : Cut :=
  ⟨t.toUInt64, edgeBits (edges.filter fun e => e &&& t == e),
    edgeBits (edges.filter fun e => e &&& t != 0 && e &&& t != e)⟩

def tests := triples.map fun ts => ts.map cut

/-- Ten is a veto. Otherwise charge the number of inner triples which
    can close with the given exterior triple. -/
def loss (t : Cut) (r : Row) : Nat :=
  let a := r.resources
  if a &&& t.crossing != 0 then 0 else
  let pair := a &&& t.inside != 0
  let three := r.unit == 1 || r.unit == 65536 ||
    r.unit == 0x10000000 || r.unit == 0x100000000
  if three && !pair then 10
  else if a &&& t.verts != 0 then (if pair then 10 else 0)
  else if !pair then 1
  else if a &&& 511 == 0 then (if three then 1 else 0)
  else if three then 2 else 1

def rescueFor (tests : Array (Array Cut)) (initial : Nat) (chosen : List Row) := tests.any fun ts =>
  initial + ts.foldl (fun n t => n + chosen.foldl (fun v r => v+loss t r) 0) 0 < 10

/-- Every complete cover has a winning repartition. As well as ordinary
    pivots, the search may branch over the compulsory exceptional color. -/
def checkFor (index : Array (Array Row)) (compulsory : Array Row)
    (tests : Array (Array Cut)) (initial : Nat) : Nat → UInt64 → UInt64 → UInt64 → List Row → Bool
  | 0, a, b, q, chosen => a == 0 && b == 0 && q == 0 && rescueFor tests initial chosen
  | k+1, a, b, q, chosen =>
    let j := choose index a b q
    let needH := !compulsory.isEmpty && a &&& 511 == 0 && q &&& 0xff0000000 != 0
    let candidates := if needH then compulsory else index[j]!
    j < 85 && has a b j && (candidates.all fun r =>
      !fits a b q r ||
        checkFor index compulsory tests initial k (a ^^^ r.resources) (b ^^^ r.marks) (q-r.unit) (r::chosen))

def trial (quota : UInt64) := checkFor index exceptionalH tests 2 15 (((1:UInt64) <<< 45)-1)
  (((1:UInt64) <<< 40)-1) quota []

theorem repaired : trial 0x10410324 = true ∧ trial 0x1100310324 = true := by native_decide
end Repartition41
#print axioms Repartition41.repaired
