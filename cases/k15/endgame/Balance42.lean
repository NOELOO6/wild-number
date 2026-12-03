import Repartition41

namespace Balance42
open Parity40
set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-- Root partner in S, mixed edges, SS edges, SSS marks, even marks. -/
structure Stat where
  partner : Nat
  mixed : Nat
  solid : Nat
  triple : Nat
  even : Nat
deriving Inhabited, BEq

def stat (p : Endgame.Pairing) (s : Nat) := Id.run do
  let ps := Endgame.edgeSet p
  let r := (ps.find? (fun v => v &&& 1 != 0)).get! >>> 7
  let es := (ps.filter (fun t => t &&& 127 == 0)).map (· >>> 7)
  let marks := (Endgame.blocked ps 14 112).map (· >>> 7)
  return Stat.mk (if r &&& s != 0 then 1 else 0)
    (es.filter (fun t => meet t s == 1)).length (es.filter (fun t => meet t s == 2)).length
    (marks.filter (fun t => meet t s == 3)).length
    (marks.filter (fun t => meet t s % 2 == 0)).length

def signatures (k : Nat) := Id.run do
  let mut out : Array Stat := #[]
  for i in [:14] do
    if Parity41.reclassify i != k || i == 6 then continue
    for s in fives do
      let v := stat Score39.examples[i]! s
      if v.even ≤ 2 && !out.contains v then out := out.push v
  return out

def kinds : Array Nat := #[0,0,0,0,0,0,1,1,2,5,5,5,5,5,5]
def stats := (Array.range 6).map signatures

def ordinary (k : Nat) (s : Stat) : Bool :=
  if s.even != 0 then false else
  match k with
  | 0 => s.partner == 1 && s.solid == 2 && s.mixed == 0
  | 1 | 2 => s.solid == 0 && s.mixed == 2*(1-s.partner)
  | _ => s.triple == 0 && s.solid + s.mixed == 2

def explore : Nat → Nat → Nat → Stat → Bool → Bool
  | 0, _, _, s, valid =>
    valid || !(s.partner == 5 && s.mixed == 20 && s.solid == 10 &&
               s.triple ≥ 10 && s.triple+s.even ≤ 12)
  | fuel+1, i, start, s, valid => Id.run do
    let k := kinds[i]!
    for j in [start:stats[k]!.size] do
      let a := stats[k]![j]!
      let n := Stat.mk (s.partner+a.partner) (s.mixed+a.mixed) (s.solid+a.solid)
        (s.triple+a.triple) (s.even+a.even)
      if n.partner > 5 || n.solid > 10 || n.mixed > 20 || n.even > 2 ||
          n.triple+n.even > 12 then continue
      let ok := ordinary k a || (k == 0 && a.partner == 0 && a.even == 1 &&
        a.solid+a.mixed == 3 && a.mixed ≥ 2)
      if !explore fuel (i+1) (if kinds[i+1]? == some k then j else 0) n (valid && ok) then
        return false
    return true

def hard := (Score42.results 42).filter (fun (r,t) => t == 1 && r[4]!+r[6]! == 2)

theorem profiles : hard.size = 2 ∧ hard.all (fun (r,_) =>
  Parity41.counts r == #[6,2,1,0,0,6,0] && r[6]! == 0) = true := by native_decide

theorem patterns : explore 15 0 0 ⟨0,0,0,0,0⟩ true = true := by native_decide

/-- Counting mixed edges and root partners controls the number of exceptions.
    d is the number of exceptional D colors, and k counts those with three
    mixed edges. h and l count G colors with one and zero mixed edges. -/
theorem multiplicities (d k h l : Nat) (hd : d ≤ 2)
    (ss : 2*(6-d)+(d-k)+h+2*l = 10) (hk : k ≤ d)
    (mix : 2*(4-d)+2*d+k+2*(6-h-l)+h = 20) (hg : h+l ≤ 6) :
    d = 2 ∧ h+2*l = k := by omega
end Balance42
