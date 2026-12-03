import Rotations

namespace RootRotation
/- Individual cases. Each vertex label is zero-based. -/
def edgeUniverse : List Nat :=
  (List.range 15).flatMap fun a => (List.range a).map fun b => 2^a+2^b

def valid (cs : List Edges) (bs : Layout) : Bool :=
  cs.length == 15 && cs.all (fun row =>
    row.length == 7 && row.all (fun e => row.all (fun f => e == f || e &&& f == 0))) &&
  edgeUniverse.all (fun edge => cs.flatten.count edge == 1) &&
  bs.length == 5 && bs.all (fun b => b.length == 3) &&
  (List.range 15).all (fun a => bs.flatten.count a == 1)

def onlyRoot (cs : List Edges) (bs : Layout) : Bool :=
  (cuts (bs.map mask)).all fun u =>
    ((cs.zipIdx).all fun (row,i) => row.any (crosses · u) == !(i == 0 && u == 7))

def noCycle (cs : List Edges) (bs : Layout) : Bool :=
  (List.range 15).all fun a => (List.range a).all fun b =>
    (List.range b).all fun c =>
      !wins cs (moved bs a b c) && !wins cs (moved bs a c b)

def fourWorks (cs : List Edges) (bs : Layout) (a b c d : Nat) : Bool :=
  [a,b,c,d].eraseDups.length == 4 && [a,b,c,d].all (· < 15) &&
  wins cs (moved (moved bs a b b) c d d)

def obstruction (cs : List Edges) (bs : Layout) (a b c d : Nat) : Bool :=
  valid cs bs && onlyRoot cs bs && noSwap cs bs && noCycle cs bs &&
  fourWorks cs bs a b c d

end RootRotation
