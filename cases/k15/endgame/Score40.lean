import Score39

/- Certificate for score 40. Witness pairs index a blocker and encode a
   division of the nine points into price cells (three bits per point for five cells). -/
namespace Score40
open Score39
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def prices : Array (Price × Array (Nat × Nat)) := #[
  (Score39.rules[11]!,
    #[(1, 174725), (2, 172709), (3, 174245), (4, 172709), (5, 141989), (6, 141989),
      (7, 141989), (8, 43685), (9, 141989), (10, 43685), (11, 43685), (14, 141989),
      (15, 141989), (16, 141989), (17, 43685), (18, 141989), (19, 141989), (20, 43685),
      (21, 141989), (22, 43685), (23, 166565), (24, 166565), (25, 43685), (26, 43685),
      (27, 43685), (28, 43685), (30, 43685), (31, 43685), (32, 43685), (33, 141989),
      (34, 43685), (35, 43685), (36, 43685), (37, 43685), (38, 43685), (39, 43685),
      (40, 43685), (41, 43685), (42, 43685), (44, 43685), (45, 43685), (46, 43685),
      (47, 43685), (48, 43685), (49, 43685), (50, 43685), (51, 43685), (52, 43685),
      (53, 43685), (54, 43685), (55, 43685), (56, 43685), (57, 43685), (58, 43685),
      (59, 43685), (60, 43685), (61, 43685), (62, 43685), (63, 43685), (64, 43685),
      (65, 43685), (66, 43685), (67, 43685), (68, 43685), (69, 43685), (70, 43685),
      (71, 43685), (72, 43685), (73, 43685), (74, 43685), (75, 43685), (76, 43685),
      (77, 43685), (78, 43685), (79, 43685), (80, 43685), (81, 43685), (82, 43685),
      (83, 43685), (84, 43685), (85, 43685), (86, 43685), (87, 43685)]),
  (Score39.rules[0]!,
    #[(1, 87380), (2, 87380), (3, 87380), (4, 87380), (7, 87380), (8, 87380),
      (9, 87380), (12, 87380), (15, 87380), (16, 87380), (17, 87380), (18, 87380),
      (19, 87380), (20, 87380), (21, 87380), (23, 87380), (24, 87380), (25, 87380),
      (26, 87380), (27, 87380), (31, 87380), (32, 87380), (34, 87380), (35, 87380),
      (36, 87380), (37, 87380), (40, 87380), (41, 87380), (42, 87380), (44, 87380),
      (48, 87380), (49, 87380), (50, 87380), (52, 87380), (54, 87380), (56, 87380),
      (57, 87380), (59, 87380), (60, 87380), (61, 87380), (69, 87380), (71, 87380),
      (72, 87380), (73, 87380), (74, 87380), (75, 87380)]),
  (Score39.rules[9]!,
    #[(14, 71338), (29, 86698), (30, 22186), (33, 71338), (43, 75178), (45, 22954),
      (64, 22186), (67, 22186)]),
  (Score39.rules[1]!,
    #[(13, 21845), (43, 70997), (62, 21845), (63, 21845), (65, 21845), (88, 21845)]),
  (Score39.rules[2]!,
    #[(0, 341), (14, 341), (29, 341), (30, 341), (33, 341)]),
  (⟨#[6, 2, 1],
      #[0, 26, 26, 39, 39, 0, 0, 39, 0, 0],
      #[68, 68, 68, -4, -30, -30, -11, -37, -37, 68, 42, 42, 29, 29, -68],
      #[65, 27, -44, -82, -75, 41, 68, -68, 15, -68, 30, 22, 23, -61], #[]⟩,
    #[(13, 151552), (45, 151552)]),
  (⟨#[5, 4],
      #[5, 0, 10, 0],
      #[17, 25, -3, 5, -3, 5, 4, 12, 20],
      #[-10, 0, -25, -25, -25, 0, 25, -25, -15, -25, -5, -15, -5, -25], #[]⟩,
    #[(0, 87040)]),
  (⟨#[3, 3, 2, 1],
      #[0, 0, 0, 2, 0, 0, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 2, 0, 0],
      #[2, 4, 3, 2, 0, 0, -1, -4, 0, 0, -1, -4, 4, 4, 3, 0, 4, 3, 0, 4, -1, -4],
      #[4, 2, -2, -4, -4, 2, 4, -4, 0, -4, 2, 0, 2, -4], #[]⟩,
    #[(63, 238912), (65, 238912), (66, 238912)]),
  (Score39.rules[6]!,
    #[(14, 5461), (43, 5461)]),
  (⟨#[2, 2, 5],
      #[0, 0, 0, 0, 0, 9, 0, 18, 18, 18],
      #[23, 34, 34, 1, -6, -6, -3, -10, -10, 34, 27, 27, 20, 20, 20],
      #[34, 12, -20, -42, -38, 20, 34, -34, 2, -34, 6, 6, 2, -30], #[]⟩,
    #[(47, 174672)]),
  (⟨#[5, 4],
      #[4, 0, 6, 0],
      #[8, 11, 1, 0, -5, -6, 12, 11, 12],
      #[12, -2, -12, -24, -18, 10, 12, -12, -7, -23, -5, -1, -11, -17], #[]⟩,
    #[(0, 87040)]),
  (⟨#[4, 3, 2],
      #[0, 0, 0, 0, 8, 8, 8, 16, 16, 0],
      #[-10, 6, 5, 6, 6, -3, -2, -2, -11, 20, 20, 11, 20, 19, 10],
      #[20, 4, -20, -36, -28, 20, 20, -20, -20, -36, -12, -12, -20, -28], #[]⟩,
    #[(43, 169216), (45, 169216)]),
  (Score39.rules[5]!,
    #[(62, 43669)]),
  (⟨#[3, 1, 2, 2, 1],
      #[0, 0, 0, 0, 8, 0, 0, 0, 16, 16, 0, 16, 16, 16, 0, 0, 0, 0, 0, 0, 20, 24, 0, 24, 0, 0, 20, 24, 20, 24, 0, 0, 24, 0, 0],
      #[27, 27, 42, 42, 6, 11, -9, 6, 6, -42, 11, -9, 6, 6, -42, 42, 22, 37, 37, -15, -42, 17, 17, -27, 40, 32, -12, 40, -12, -42],
      #[2, 6, -42, -42, -42, 6, 42, -42, -22, -42, 6, -22, 6, -42], #[]⟩,
    #[(65, 74260992), (68, 74260992)]),
  (⟨#[3, 5, 1],
      #[0, 0, 0, 0, 94, 0, 188, 188, 0, 0],
      #[112, 303, 303, 60, -31, -31, 8, -83, -83, 303, 212, 212, 121, 121, -303],
      #[303, 110, -214, -407, -355, 214, 303, -303, -68, -303, 31, -16, -21, -251], #[]⟩,
    #[(62, 152896)]),
  (Score39.rules[7]!,
    #[(63, 87360)]),
  (⟨#[5, 4],
      #[204, 0, 340, 0],
      #[755, 755, -237, -373, 21, -183, 702, 498, 430],
      #[755, 707, -435, -755, -945, 123, 755, -1135, 285, -565, -143, 163, 183, -755], #[]⟩,
    #[(0, 87040)])]

def signature (row : Array Nat) := doubleTypes.foldl (fun n i => 10*n + row[i]!) 0

def unresolved : Array Nat := #[20130, 21030, 10010121, 10010220, 10011120, 10012002, 10013001, 20000211, 20001003, 20001210, 20002002, 20003001, 20011003, 20012002, 20013001, 30002002, 30003001]

def blockers := BlockCatalogue.catalogue.filter (fun h => h.size ≤ 40)

def rows40 := (makeRowsUpTo 4 totalRoles (Array.replicate kinds.size 0)
    0 0 doubleTypes.toList).filter fun x =>
  (doubleTypes.foldl (fun n i => n + x[i]!*extra kinds[i]!) 0 == 4) &&
  decide (x.toList ≤ (swapped x).toList)

def demandsFor (blockers : Array (Array Nat)) (p : Price × Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  let table := lookup3 p.1.sizes.size
  let allowed := assignments p.1.sizes 9
  let mut out := #[]
  for (i,c) in p.2 do
    if i ≥ blockers.size || !allowed.contains c then return #[]
    let need := blockers[i]!.foldl (fun s t =>
      s + weight p.1 table c (BlockCatalogue.points t)) 0
    out := out.push (i,need)
  return out

def demands40 := demandsFor blockers

def witnesses := prices.map demands40

def ruledOutBy (blockers : Array (Array Nat))
    (prices : Array (Price × Array (Nat × Nat))) (witnesses : Array (Array (Nat × Nat)))
    (row : Array Nat) : Array Bool := Id.run do
  let mut covered := Array.replicate blockers.size false
  for j in [:prices.size] do
    let rule := prices[j]!.1
    let cap := min (budget rule row) (budget rule (swapped row))
    for (i,need) in witnesses[j]! do
      if cap < (need : Int) then covered := covered.set! i true
  return covered

def ruledOut := ruledOutBy blockers prices witnesses

def passes (row : Array Nat) := (ruledOut row).all id

def certified := rows40.filter (fun r => !unresolved.contains (signature r))

theorem integer_prices : prices.all (fun p => pricesValid p.1) = true := by native_decide

theorem classification : rows40.size = 86 ∧ blockers.size = 89 ∧
    certified.size = 69 ∧ certified.all passes = true := by native_decide

/-- An unresolved start uses fourteen or fifteen colors and has four
    doubled colors incident to the root. -/
theorem simple_test : rows40.all (fun r =>
    !unresolved.contains (signature r) ||
    (r[0]! ≤ 1 && r[4]! + r[6]! == 0)) = true := by native_decide

def cross (r : Array Nat) := r[9]! + r[13]!

def maxDegree (b : Array Nat) := (Array.range 9).foldl (fun v i =>
    max v ((b.filter (fun t => t.testBit i)).size)) 0

def obstruction (r : Array Nat) : Bool := Id.run do
  let gone := ruledOut r
  for i in [:blockers.size] do
    if !gone[i]! then
      if cross r == 4 then
        if i != 0 then return false
      else if maxDegree blockers[i]! < 26 then
        if cross r != 0 || i != 13 then return false
  return true

theorem alternatives : rows40.all (fun r =>
    !unresolved.contains (signature r) ||
    ((cross r == 4 || (cross r ≤ 1 && r[0]! == 0)) && obstruction r)) = true :=
  by native_decide

theorem parity : blockers[0]!.size = 40 ∧ blockers[0]!.all (fun t =>
    ((Array.range 5).filter (fun i => t.testBit i)).size % 2 == 1) = true ∧
    blockers[13]!.size = 40 ∧ maxDegree blockers[13]! = 22 := by native_decide

end Score40
#print axioms Score40.classification
