import Std

namespace WildEvenClasses
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
abbrev Perm := Array Nat
structure Catalogue where
  n : Nat
  id : Nat
  generators : List Perm
  classes : List (Nat × Perm)
  deriving Inhabited

def nums (s : String) := ((s.splitOn " ").filterMap String.toNat?).toArray
def data := ((include_str "classes.txt").splitOn "group ").filterMap fun part =>
  let lines := (part.splitOn "\n").filter (· != "")
  if lines.isEmpty then none else
  let stamp := nums lines.head!
  let gs := lines.filterMap fun s => if s.startsWith "generator " then some (nums s) else none
  let cs := lines.filterMap fun s => if s.startsWith "class " then
    let q := nums s
    some (q[0]!,q.extract 1 q.size) else none
  some (⟨stamp[0]!,stamp[1]!,gs,cs⟩ : Catalogue)

def conjugate (g p : Perm) := Id.run do
  let mut q := p
  for (v,i) in p.toList.zipIdx do q := q.set! g[i]! g[v]!
  return q

def orbit (gs : List Perm) (rep : Perm) (size : Nat) : Array Perm := Id.run do
  let mut seen : Std.HashSet Perm := {rep}
  let mut found := #[rep]
  for i in [:size] do
    if i ≥ found.size then break
    let p := found[i]!
    for g in gs do
      let q := conjugate g p
      if !seen.contains q then
        seen := seen.insert q
        found := found.push q
  return found

def weights (id : Nat) :=
  let row := ((include_str "edge-weights.txt").splitOn "\n").find? (fun s =>
    s.startsWith (toString id ++ " "))
  ((row.get!.splitOn " ")[1]!.toList.map (fun c => c.toNat-'0'.toNat)).toArray

def charge (w : Array Nat) (p : Perm) := Id.run do
  let mut s := 0
  let mut k := 0
  for i in [:p.size] do
    for j in [i+1:p.size] do
      if p[i]! == j then s := s+w[k]!
      k := k+1
  return s

def bit (i : Nat) := 1 <<< i
def pop (a : Nat) : Nat := Id.run do
  let mut x := a
  let mut n := 0
  while x != 0 do
    x := x &&& (x-1)
    n := n+1
  return n

/-- Every still unrepresented neighbor of the distinguished vertex needs its
    own compatible matching. Branch on the smallest remaining domain. -/
def cover (domain allow : Array Nat) : Nat → Nat → List Nat → Bool
  | 0, _, pending => pending.isEmpty
  | fuel+1, live, pending => Id.run do
    if pending.isEmpty then return true
    let mut best := 10000
    let mut pivot := 0
    let mut options := 0
    for x in pending do
      let choices := domain[x]! &&& live
      if choices == 0 then return false
      let count := pop choices
      if count < best then
        best := count
        options := choices
        pivot := x
    let remaining := pending.erase pivot
    for _ in [:best] do
      let next := options &&& (options-1)
      let index := (options ^^^ next).log2
      if cover domain allow fuel (live &&& allow[index]!) remaining then return true
      options := next
    return false

def noMathieuPalette (ps : Array Perm) : Bool := Id.run do
  let mut edges := Array.replicate (22*22) 0
  for (p,i) in ps.toList.zipIdx do
    for (y,x) in p.toList.zipIdx do edges := edges.modify (22*x+y) (· ||| bit i)
  let u := bit ps.size-1
  let allow := ps.map (fun p => u ^^^ p.toList.zipIdx.foldl
    (fun bad (y,x) => bad ||| edges[22*x+y]!) 0)
  let obligations := ((List.range' 1 21).erase ps[0]![0]!)
  return !(cover (edges.extract 0 22) allow 21 allow[0]! obligations)

def correct (g : Catalogue) : Bool := Id.run do
  let mut ps : Array Perm := #[]
  for (size,rep) in g.classes do
    let cls := orbit g.generators rep size
    if cls.size != size then return false
    ps := ps++cls
  if !ps.all (fun p => p.size == g.n && (List.range g.n).all (fun x =>
      p[x]! < g.n && p[x]! != x && p[p[x]!]! == x)) then return false
  if g.n == 22 then return g.classes.length == 1 && ps.size == 1386 && noMathieuPalette ps
  let w := weights g.id
  return g.n == 40 && w.size == 780 && w.toList.sum%3 == 1 && ps.all (fun p => charge w p%3 == 0)

theorem exceptional_classes : data.length=4 ∧ data.all correct=true := by native_decide

end WildEvenClasses
