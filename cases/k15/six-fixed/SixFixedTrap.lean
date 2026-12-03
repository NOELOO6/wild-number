import PartialLayouts15
import FixedVertexBound
import Teams

namespace WildSixFixed
open Teams Finset WildExact WildPartialCuts
local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) :=
  (inferInstance : LinearOrder (Fin m)).toDecidableEq
set_option maxRecDepth 30000

/-- Bitmask labels in the partition enumeration use vertex 5 as singleton. -/
def palette : List Matching :=
  [[33,18,12,192,1280,2560,20480,40960],
   [34,5,24,768,1088,2176,36864,24576],
   [36,10,17,3072,4160,8320,16640,33280],
   [40,20,3,12288,320,640,17408,34816],
   [48,9,6,49152,576,384,5120,10240],
   [96,16385,258,4100,136,2064,8704,33792],
   [160,32769,514,8196,72,1040,4352,18432],
   [288,129,16386,2052,1032,8208,32832,4608],
   [544,65,32770,1028,2056,4112,16512,8448],
   [1056,8193,2050,68,264,32784,4224,16896],
   [2080,4097,1026,132,520,16400,8256,33024],
   [4128,1025,8194,260,16392,528,2112,32896],
   [8224,2049,4098,516,32776,272,1152,16448],
   [16416,257,66,32772,8200,144,1536,6144],
   [32800,513,130,16388,4104,80,2304,9216]]

def reflect (v : Nat) := if v<6 then v else v ^^^ 1
def act (s : Nat) := ((List.range 16).filter s.testBit).foldl (fun a v => a ||| bit (reflect v)) 0

/-- A grouping preserved as a set of blocks contains the reflected triple
as soon as it contains the triple at the least unused point. -/
def assemble : Nat → List Nat → List Grouping
  | _, [] => [[]]
  | 0, _::_ => []
  | n+1, a::xs => (unorderedPairs xs (fun b c => bit a ||| bit b ||| bit c)).flatMap fun t =>
    let u := act t
    let rem := a::xs
    if t != u && t &&& u != 0 then [] else
    if !((List.range 16).all (fun v => !u.testBit v || rem.contains v)) then [] else
    (assemble n (rem.filter (fun v => !((t ||| u).testBit v)))).map
      (fun rest => if t==u then t::rest else t::u::rest)

def layouts := assemble 5 ((List.range 16).erase 5)
def closedCuts := (palette.flatMap closedSides).toFinset
def loses (l : Grouping) := (unorderedPairs (bit 5::l) (· ||| ·)).any (fun s => decide (s ∈ closedCuts))

theorem invariant_layouts_fail : layouts.length=920 ∧ layouts.all loses=true := by native_decide

/-- In graph coordinates, exchange 5 and 15 so the deletion is the standard last vertex. -/
private def name (v : Nat) : Nat := if v==5 then 15 else if v==15 then 5 else v
private def paint (x y : V) : C :=
  if x=y then 0 else Fin.ofNat' 15 (palette.findIdx (fun row => row.contains (pair (name x.val) (name y.val))))

def coloring : Coloring 16 15 where
  paint := paint
  symm := by native_decide
  proper := by native_decide

private def move (v : V) : V := Fin.ofNat' 16 (name (reflect (name v.val)))
private def swapColor (c : C) : C := if c<5 then c else Fin.ofNat' 15 (5+((c.val-5) ^^^ 1))
def reflection : Equiv.Perm V := ⟨move,move,by native_decide,by native_decide⟩
def colors : Equiv.Perm C := ⟨swapColor,swapColor,by native_decide,by native_decide⟩

theorem genuine_symmetry : FixedVertices.respects coloring reflection colors ∧
    (FixedVertices.fixedSet reflection).card=6 ∧ reflection (Fin.last 15)=Fin.last 15 := by
  unfold FixedVertices.respects
  native_decide

def data : K15Data :=
  (List.finRange 16).flatMap (fun x => ((List.finRange 16).filter (fun y => decide (x<y))).map
    (fun y => (x,y,coloring.paint x y)))

def working (i : Fin 5) : Finset V := match i.val with
  | 0 => {0,1,6}
  | 1 => {2,3,7}
  | 2 => {4,8,11}
  | 3 => {9,10,12}
  | _ => {13,14,5}

theorem exact_deletion : Exact (restrict coloring) 10 := by
  apply exact_of_partial_layout data working
    (fun e he => of_decide_eq_true
      (List.all_eq_true.mp (by native_decide : data.all (fun e => decide (e.1 ≠ e.2.1))=true) e he))
    (by decide) (by change ∀ i j : Fin 5, i ≠ j → Disjoint (working i) (working j); decide)
    (by decide) (by native_decide)
  intro e he
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp he
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp hx
  subst e
  have lt : x<y := of_decide_eq_true (List.mem_filter.mp hy).2
  exact augment_restrict_edge (by decide) coloring x y (ne_of_lt lt)

#print axioms exact_deletion
#print axioms invariant_layouts_fail
end WildSixFixed
