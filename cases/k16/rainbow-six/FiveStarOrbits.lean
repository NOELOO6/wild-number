import Std
namespace WildFiveStar

/-- Edges of the rainbow five-set in increasing lexicographic order. -/
def edges := (Array.range 5).flatMap fun i =>
  ((Array.range 5).filter (i < ·)).map fun j => (i,j)

-- The two repeated-color spoke positions are normalized to 0 and 1.
def options := (Array.range 10).flatMap fun a => ((Array.range 10).filter fun b =>
  a != b && edges[a]!.1 != 0 && edges[a]!.2 != 0 &&
  edges[b]!.1 != 1 && edges[b]!.2 != 1).map fun b => (a,b)

def residual := (#[2,3,4] : Array Nat).flatMap fun i =>
  ((#[2,3,4] : Array Nat).filter (· != i)).flatMap fun j =>
  #[#[0,1,i,j,9-i-j],#[1,0,i,j,9-i-j]]

def move (p : Array Nat) (e : Nat) :=
  let (i,j) := edges[e]!
  edges.toList.idxOf (min p[i]! p[j]!,max p[i]! p[j]!)

def orbit (a b : Nat) := (residual.map fun p =>
  if p[0]! == 0 then (move p a,move p b) else (move p b,move p a)).toList.eraseDups

def reps := #[(4,1),(4,2),(4,7),(4,9),(7,8)]
def orbits := reps.map (fun (a,b) => orbit a b)
theorem coverage : options.size=33 ∧ orbits.map List.length = #[3,6,12,6,6] ∧
    options.all (fun z => (orbits.filter (fun o => o.contains z)).size == 1) = true ∧
    orbits.all (fun o => o.all (options.contains ·)) = true := by native_decide
end WildFiveStar
