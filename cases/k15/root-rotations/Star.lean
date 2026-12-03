import FourVertices

namespace RootRotation
def choices (v : Nat) : List Nat := v :: List.range' 3 12

/-- Leave each point of {0,1,2} in place, or exchange it with a distinct
    outside vertex. This exhausts all layouts with no transfers between
    exterior blocks, up to the order within each block. -/
def noStar (cs : List Edges) (bs : Layout) : Bool :=
  (choices 0).all fun x => (choices 1).all fun y => (choices 2).all fun z =>
    x == y || y == z || x == z ||
      !wins cs (moved (moved (moved bs 0 x x) 1 y y) 2 z z)

end RootRotation
