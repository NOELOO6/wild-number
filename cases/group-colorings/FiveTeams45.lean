import Std

namespace WildGroups.FiveTeams45
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def layout := "323434300424011300424313141004122220331411202".toList.map (fun c => c.toNat-48)
def fact : Nat → Nat | 0 => 1 | n+1 => (n+1)*fact n
def pairings : Nat → Nat | 0 => 1 | 1 => 1 | n+2 => (n+1)*pairings n
/-- Number of perfect matchings when k is even, or near-perfect matchings
with an unspecified bye when k is odd. -/
def home (k : Nat) := if k%2==0 then pairings k else k*pairings (k-1)

def row (i : Nat) := (List.range 5).map (fun t => ((layout.drop (3*i)).take 3).count t)
def regions : List (List Nat) := Id.run do
  let mut all := [List.replicate 5 0]
  for i in [:14] do
    let r := row i
    all := all ++ all.map (fun s => List.zipWith (·+·) s r)
  return all.tail

def cuts (s : List Nat) (h : Nat) :=
  let a := s[(h+1)%5]!
  let b := s[(h+2)%5]!
  if a != s[(h+4)%5]! || b != s[(h+3)%5]! then 0 else
    home s[h]! * home (9-s[h]!) * fact a * fact (9-a) * fact b * fact (9-b)
def sums := (List.range 5).map (fun h => regions.foldl (fun a s => a+cuts s h) 0)
def denominator := home 9*(fact 9)^2

theorem drawing : layout.length=45 ∧ (List.range 5).all (fun t => layout.count t == 9) = true ∧
    sums=List.replicate 5 2488444416000 ∧ 9*sums.sum*37044=33335*denominator ∧
    9*sums.sum < denominator := by native_decide

#print axioms drawing
end WildGroups.FiveTeams45
