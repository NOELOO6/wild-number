import ProfileStars

namespace WildSelectedStars
open RainbowSix WildProfileStars

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Values 0, 1, and 2 represent an unsettled split, a narrow split,
and a split that wins on its own. The base-five digits count doubled
colors in the ordering of Score39.doubleTypes. -/
def verdicts : ByteArray := Id.run do
  let narrow := (Parity40.remaining.filter fun r => Score40.cross r == 1).flatMap
    fun r => #[WildWinningProfiles.key r,WildWinningProfiles.key (Score39.swapped r)]
  let mut result := ByteArray.emptyWithCapacity 390625
  for code in [:390625] do
    let digit := fun i => code / 5^i % 5
    let h := digit 4 + digit 5 + digit 6 + digit 7
    let j := digit 1 + digit 2
    let hit := h+3*j<4 || (h==2 && j==1) || (h==0 && j==2) || table[code]! == 1
    result := result.push (if hit then 2 else if narrow.contains code then 1 else 0)
  return result

/-- The allowed root positions form a prefix in the order inherited from
the eight-vertex frame after a deletion. -/
def finishes (roots : Nat) (frame : Array Nat) := Id.run do
  let mut first := Array.replicate 15 21
  let mut repeated := #[]
  for e in [:frame.size] do
    let c := frame[e]!
    let i := first[c]!
    if i == 22 then return false
    if i == 21 then first := first.set! c e
    else
      repeated := repeated.push (21*i+e)
      first := first.set! c 22
  for r in [:roots] do
    let mut narrow := 0
    for i in [:10] do
      let row := weightTable[10*r+i]!
      let code := repeated.foldl (fun v j => v + row[j]!) 0
      let verdict := verdicts[code]?.getD 0
      if verdict == 2 then return true
      if verdict == 1 then
        narrow := narrow + 1
        if narrow == 2 then return true
  return false

def preserving (roots : Nat) : Array Transform := transforms.filter fun (p,_) =>
  (ran roots).all (fun i => starGet p i < roots)

def noCover (roots expectedStars expectedOrbits : Nat) := Id.run do
  let ss := generateWith (fun x => finishes roots (firstFrame x)) 0 0 0 6
  let maps := preserving roots
  let reps := orbitsWith maps ss
  if ss.size != expectedStars || reps.size != expectedOrbits then return false
  let some graph := graphWith (outsideWith fun d => finishes (roots - (if d < roots then 1 else 0))) maps ss reps | return false
  let cv := cells ss
  let needed := (ran 90).foldl (fun z i => if cv[i]! == 0 then z else z ||| bit i) 0
  if (ran 6).any (fun v => ((ran 15).filter fun c => needed.testBit (15*v+c)).size != 10) then
    return false
  let use := ss.map duties
  for a in reps do
    let i := ss.toList.idxOf a
    if !exclude graph cv use (needed ^^^ use[i]!) graph[i]! 10 then return false
  return true

end WildSelectedStars
