import SelectedStars

namespace WildSelectedStars
open RainbowSix

private def encode (colors : Array Nat) := colors.zipIdx.foldl (fun a (c,i) => a ||| (c <<< (4*i))) 0

/-- The first pairwise-compatible covers printed by the searches with one
and two prescribed candidates. The list order names the exterior vertices. -/
def oneCandidate := (#[#[5,1,0,3,2,6],
  #[6,2,3,0,13,1],
  #[7,3,2,1,0,10],
  #[8,4,6,7,1,9],
  #[9,13,14,11,8,12],
  #[11,10,12,8,6,5],
  #[10,11,13,14,4,7],
  #[12,14,8,4,11,2],
  #[14,9,4,10,5,3],
  #[13,12,7,5,9,0]]).map encode

def twoCandidates := (#[#[5,1,0,3,4,2],
  #[6,2,4,14,5,10],
  #[8,12,7,4,13,6],
  #[10,11,12,7,2,1],
  #[9,4,13,5,0,7],
  #[11,13,14,0,6,5],
  #[12,3,8,10,1,0],
  #[14,9,2,11,8,12],
  #[13,10,3,8,11,9],
  #[7,14,6,1,9,3]]).map encode

def uses (a c : Nat) := (ran 6).any fun i => starGet a i == c

/-- The color is absent on this star and every possible exterior partner
either already uses it or supplies a winning seven-point restriction. -/
def stranded (roots : Nat) (ss : Array Nat) (i c : Nat) := Id.run do
  if i ≥ ss.size || uses ss[i]! c then return false
  for j in [:ss.size] do
    if i != j && !uses ss[j]! c then
      let frame := draw ss[i]! ss[j]! c
      if !(ran 6).any (fun d => finishes (roots - (if d < roots then 1 else 0))
        (decks[d]!.map (frame[·]!))) then return false
  return true

theorem cover_obstructions : stranded 1 oneCandidate 8 13 = true ∧
    stranded 2 twoCandidates 1 9 = true := by native_decide

#print axioms cover_obstructions
end WildSelectedStars
