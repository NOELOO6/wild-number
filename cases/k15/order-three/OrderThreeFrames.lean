import OrderThreeClasses

namespace WildOrderThree.Four
open Teams

set_option maxHeartbeats 0
set_option maxRecDepth 200000

def step (v : Nat) := if v<12 then 3*(v/3)+(v+1)%3 else v

def orbitEdges (a b d : Nat) : Matching :=
  (List.range 3).map fun i => pair (3*a+i) (3*b+(i+d)%3)

def fixedOptions : List Matching := ([(0,1,2,3),(0,2,1,3),(0,3,1,2)] :
    List (Nat × Nat × Nat × Nat)).flatMap fun (a,b,c,d) =>
  (List.range 3).flatMap fun i => (List.range 3).map fun j =>
    orbitEdges a b i ++ orbitEdges c d j

def frames := (unorderedTriples fixedOptions (fun a b c => [a,b,c])).filter fun f =>
  decide f.flatten.Nodup

/-- The source ring numbered zero can have phase zero: rotating all target rings
by the same phase preserves a rotation-invariant matching. -/
def maps : List (Array Nat) := Id.run do
  let mut out := []
  for a in List.range 4 do
    for b in List.range 4 do
      for c in List.range 4 do
        for d in List.range 4 do
          let p := #[a,b,c,d]
          if p.toList.Nodup then
            for shifts in List.range 27 do
              for sign in [1,2] do
                let f := (List.range 16).map fun v =>
                  if v≥12 then v else
                    let r:=v/3
                    let h:=if r==0 then 0 else shifts/(3^(r-1))%3
                    3*p[r]!+(sign*(v%3)+h)%3
                out := f.toArray :: out
  return out

def legal (p : Array Nat) := p.size==16 && p.all (· < 16) && decide p.toList.Nodup &&
  (List.range' 12 4).all (fun v => p[v]! == v) && ([1,2] : List Nat).any fun sign =>
    (List.range 16).all fun v => p[step v]! == if sign==1 then step p[v]! else step (step p[v]!)

def frameCode (p : Array Nat) (m : List Matching) := (m.map (label p)).mergeSort

def representatives : List (List Matching) :=
  [[[9,18,36,576,1152,2304],[10,20,33,640,1280,2112],[12,17,34,768,1088,2176]],
   [[9,18,36,576,1152,2304],[10,20,33,640,1280,2112],[65,130,260,520,1040,2080]],
   [[9,18,36,576,1152,2304],[10,20,33,640,1280,2112],[65,130,260,528,1056,2056]],
   [[9,18,36,576,1152,2304],[10,20,33,640,1280,2112],[72,144,288,513,1026,2052]],
   [[9,18,36,576,1152,2304],[10,20,33,640,1280,2112],[72,144,288,514,1028,2049]],
   [[9,18,36,576,1152,2304],[65,130,260,520,1040,2080],[72,144,288,513,1026,2052]],
   [[9,18,36,576,1152,2304],[65,130,260,520,1040,2080],[72,144,288,514,1028,2049]],
   [[9,18,36,576,1152,2304],[65,130,260,520,1040,2080],[80,160,264,514,1028,2049]],
   [[9,18,36,576,1152,2304],[65,130,260,528,1056,2056],[72,144,288,516,1025,2050]]]

def frameCheck := Id.run do
  let mut codes : Std.HashSet (List Nat) := ∅
  for p in maps do
    for m in representatives do
      codes := codes.insert (frameCode p m)
  let ids := (List.range 16).toArray
  return codes.size==1719 && frames.all (fun m => codes.contains (frameCode ids m))

theorem fixed_actions : maps.length=1296 ∧ maps.all legal=true := by native_decide
theorem nine_fixed_frames : fixedOptions.length=27 ∧ frames.length=1719 ∧
    representatives.length=9 ∧ frameCheck=true := by native_decide

#print axioms fixed_actions
#print axioms nine_fixed_frames
end WildOrderThree.Four
