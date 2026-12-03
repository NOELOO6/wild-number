import OrderThreeCensus
namespace WildOrderThree
open Teams
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def representatives : List Matching :=
  [[6,24,96,384,1536,6144,24576,32769],
   [6,24,96,384,4608,10240,17408,32769],
   [6,24,96,640,2304,5120,24576,32769],
   [6,24,96,640,3072,4352,24576,32769],
   [6,24,96,640,4352,10240,17408,32769],
   [6,72,160,272,4608,10240,17408,32769],
   [6,72,272,544,4224,10240,17408,32769],
   [6,72,528,1152,4128,8448,18432,32769],
   [6,72,528,1152,4128,10240,16640,32769],
   [6,72,528,1280,4128,10240,16512,32769],
   [10,36,80,384,1536,6144,24576,32769],
   [10,36,80,384,4608,10240,17408,32769],
   [10,48,68,384,1536,6144,24576,32769],
   [10,48,68,384,4608,10240,17408,32769],
   [10,68,160,272,1536,6144,24576,32769]]

def origins : List (Array Nat) := Id.run do
  let mut result := []
  for a in List.range' 1 4 do
    for b in List.range' 1 4 do
      for c in List.range' 1 4 do
        for d in List.range' 1 4 do
          let p := #[0,a,b,c,d]
          if p.toList.Nodup then
            for shifts in List.range 81 do
              for sign in [1,2] do
                let map := (List.range 16).map fun v =>
                  if v==15 then 15 else
                    let r:=v/3
                    let h:=if r==0 then 0 else shifts/(3^(r-1))%3
                    3*p[r]!+(sign*(v%3)+h)%3
                result := map.toArray :: result
  return result

def actionOK (p : Array Nat) :=
  p.size == 16 && p[0]! == 0 && p[15]! == 15 && p.all (· < 16) &&
    decide p.toList.Nodup && ([1,2] : List Nat).any fun sign =>
      (List.range 16).all fun v => p[rotate v]! ==
        if sign==1 then rotate p[v]! else rotate (rotate p[v]!)

def edgeIndex (a b : Nat) := (max a b)*(max a b - 1)/2 + min a b

def label (p : Array Nat) (m : Matching) := m.foldl (fun s e =>
  let y:=e.log2
  let x:=(e ^^^ bit y).log2
  s ||| bit (edgeIndex p[x]! p[y]!)) 0

def images : Std.HashSet Nat := Id.run do
  let mut found := ∅
  for p in origins do
    for m in representatives do
      found := found.insert (label p m)
  return found

def classCheck := Id.run do
  let found:=images
  let vertices:=(List.range 16).toArray
  return found.size==9342 && heavyMatches.all (fun m => found.contains (label vertices m))

theorem order_three_actions : origins.length=3888 ∧ origins.all actionOK=true := by native_decide
theorem fifteen_classes : representatives.length=15 ∧ classCheck=true := by native_decide

#print axioms order_three_actions
#print axioms fifteen_classes

end WildOrderThree
