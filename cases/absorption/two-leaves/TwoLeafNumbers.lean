import Mathlib.Data.Nat.Choose.Basic
namespace WildTwoLeafNumbers
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def choose := Nat.fast_choose
def pairings (v : Nat) : Nat := if v%2=0 then (List.range (v/2)).foldl (fun a i => a*(2*i+1)) 1 else 0
def raw (j d : Nat) := pairings (3*j+d)
def idx (j d : Nat) := 4*j+d

/-- Connected pairings on j labeled triples and d labeled singleton terminals. -/
def connected (t : Nat) : Array Nat := Id.run do
  let mut tbl := #[0,0,1,0]
  for j in [1:t+1] do
    for d in [:4] do
      let mut bad := 0
      for h in [1:j+1] do
        for k in [:d+1] do
          if h != j || k != d then
            bad := bad+choose (j-1) (h-1)*choose d k*tbl[idx h k]!*raw (j-h) (d-k)
      tbl := tbl.push (raw j d-bad)
  return tbl

def terminalParts : List (List Nat) := [[7],[1,6],[2,5],[4,3],[1,2,4]]
def pop (m : Nat) := ((List.range 3).filter m.testBit).length

/-- Each entry specifies the terminals of one component as a bit mask.
    The two ordinary marked vertices have bits 1 and 2. -/
def saving (t : Nat) (parts : List Nat) (sizes : List Nat) :=
  let remote := (parts.zip sizes).countP (fun (m,j) => m &&& 6 == 0 && j>0 && j<t)
  3-remote

def compositions : Nat → Nat → List (List Nat)
  | 0,t => if t=0 then [[]] else []
  | k+1,t => (List.range (t+1)).flatMap fun j => (compositions k (t-j)).map (j :: ·)

def totalSaving (t : Nat) := Id.run do
  let conn := connected t
  let mut earned := 0
  for M in terminalParts do
    for blanks in [:4-M.length] do
      let P := M++List.replicate blanks 0
      for J in compositions P.length t do
        let extras := J.drop M.length
        if extras.contains 0 || extras != extras.mergeSort (·≤·) then continue
        let mut k := t
        let mut ways := 1
        for (m,j) in P.zip J do
          ways := ways*choose k j*conn[idx j (pop m)]!
          k := k-j
        if extras.length==2 && extras[0]! == extras[1]! then ways := ways/2
        earned := earned+saving t P J*ways
  return earned

def certified (n perMillion : Nat) :=
  let t := (n-2)/3
  let den := pairings (n+1)
  decide (n=3*t+2 ∧ 1000000*n*totalSaving t ≥
    (3000000*(n-1)+3*perMillion)*den)

theorem table :
    ([(17,143190),(23,40795),(29,32037),(35,62882),(41,105403),
       (47,146993),(53,183015),(59,212554),(65,236206),(71,255017)] : List (Nat × Nat)).all
       (fun (n,b) => certified n b)=true := by native_decide
end WildTwoLeafNumbers
