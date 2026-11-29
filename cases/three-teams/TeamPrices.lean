import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

namespace WildTeams.Prices
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Edge := Nat × Nat
abbrev Profile := List Edge × List Edge

def insideEdges (r : Nat) : List Edge := (List.range (r+1)).flatMap fun i =>
  ((List.range (r+1)).filter (i < ·)).map (i, ·)

def acrossEdges (r : Nat) : List Edge := (List.range r).flatMap fun i =>
  (List.range r).map (i, ·)

def subsets : List α → List (List α)
  | [] => [[]]
  | a::xs => let s := subsets xs; s ++ s.map (a :: ·)

def profiles (r : Nat) : List Profile :=
  (([] :: (insideEdges r).map ([·])) : List (List Edge)).flatMap fun a =>
    ((subsets (acrossEdges r)).filter fun b =>
      (b.map Prod.fst).Nodup ∧ (b.map Prod.snd).Nodup).map (a, ·)

def marked (mask : Nat) (i : Nat) := mask.testBit i

def selected (r mask : Nat) := ((List.range r).filter (marked mask)).length

/-- Number of compatible choices of three residual subsets of sizes a,b,c.
The stationary vertex has index r in the within-team matching. -/
def extensions (m : Nat) (p : Profile) (mask a b c : Nat) : Nat := Id.run do
  let r := m%3
  let markA i := if i=r then decide ((a+selected r mask)%2=1) else marked mask i
  if !(p.1.all fun (i,j) => markA i == markA j) ||
      !(p.2.all fun (i,j) => marked mask i == marked mask j) then return 0
  let requiredA := ((List.range (r+1)).filter fun i =>
    markA i && !(p.1.any fun (u,v) => u==i || v==i)).length
  let requiredB := ((List.range r).filter fun i =>
    marked mask i && !(p.2.any fun e => e.2==i)).length
  let requiredC := ((List.range r).filter fun i =>
    marked mask i && !(p.2.any fun e => e.1==i)).length
  if a<requiredA || (a-requiredA)%2 != 0 || b<requiredB || c<requiredC ||
      b-requiredB != c-requiredC then return 0
  return ((m+1)/2+p.1.length-(r+1)).choose ((a-requiredA)/2) *
    (m+p.2.length-2*r).choose (b-requiredB)

def clear (m : Nat) (p : Profile) := (List.range (2^(m%3))).all fun mask =>
  mask==0 || extensions m p mask 0 0 0 == 0

def permFactor (n a : Nat) := a.factorial*(n-a).factorial

def charge (m : Nat) (p : Profile) : Nat := Id.run do
  let k := m/3
  let n := m-m%3
  let mut ans := 0
  for mask in [:2^(m%3)] do
    for u in [:k+1] do
      for v in [:k+1] do
        for w in [:k+1] do
          let j := selected (m%3) mask+u+v+w
          if 0<j && 2*j≤m then
            let a := 2*u+w
            let b := 2*v+u
            let c := 2*w+v
            let count := extensions m p mask a b c
            ans := ans+k.choose u*k.choose v*k.choose w*count*
              permFactor n a*permFactor n b*permFactor n c
  return ans

structure Rule where
  m : Nat
  ppm : Nat
  price : List Int
deriving Repr

def rules : List Rule := [
  ⟨5,1000000,[0,0,0,0,0,0,0,0]⟩,
  ⟨7,113317,[42223,-42222,42222]⟩,
  ⟨9,51004,[35148]⟩,
  ⟨11,41845,[23409,-197,-12133,-12133,23873,11936,11936,38604]⟩,
  ⟨13,248530,[18672,-11366,19120]⟩,
  ⟨15,357805,[14271]⟩,
  ⟨17,418627,[10086,-725,-5635,-5635,9821,4911,4911,14681]⟩,
  ⟨19,539791,[7948,-5340,7731]⟩,
  ⟨21,606124,[6252]⟩,
  ⟨23,637906,[4880,-498,-3211,-3211,4583,1871,2712,6212]⟩,
  ⟨25,697054,[4009,-3046,3803]⟩]

def check (r : Rule) : Bool := Id.run do
  let m := r.m
  let s := m%3
  let n := m-s
  let total : Int := (n.factorial^3 : Nat)
  let allowed := r.price.head!
  let tail := r.price.tail
  if tail.length != (insideEdges s).length+(acrossEdges s).length then return false
  if 3*((m : Int)*allowed+tail.sum)+(r.ppm : Int)>1000000 then return false
  return (profiles s).all fun p => !clear m p || Id.run do
    let used := ((insideEdges s).map fun e => p.1.contains e) ++
      ((acrossEdges s).map fun e => p.2.contains e)
    let bill := allowed+((tail.zip used).map fun (a,u) => if u then a else 0).sum
    return decide (1000000*(charge m p : Int)≤total*bill)

/-- Every compatible single-color profile obeys its price, and their total
leaves the stated fraction of labeled completions. -/
theorem checked_rules : rules.all check = true := by native_decide

#print axioms checked_rules
end WildTeams.Prices
