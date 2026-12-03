import Std

namespace WildNumber.JointSocketBands

abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
abbrev Slab := Nat × Nat × Nat × Nat

def rows : List Row := [
  (926,950,0,2361,38757,103860,27526752187704,975528383955,26549982549276),
  (926,950,2362,4723,51748,127480,27679757973420,1000416715356,26679107155308),
  (926,950,4724,7085,64739,151100,27654011038416,1022153072568,26631608586713),
  (926,950,7086,9448,78612,174730,27538998500076,1042066045401,26496399706285),
  (951,975,0,1176,40182,73400,27156435680052,952765367305,26203126235269),
  (951,975,0,1176,73401,94860,27162059659644,952770566476,26208509986587),
  (951,975,1177,2352,46656,73400,27314302888362,965910037918,26348380857255),
  (951,975,1177,2352,73401,106620,27343622526906,967158584137,26376312216355),
  (951,975,2353,3529,53124,91636,27412541131416,980078100358,26432420041615),
  (951,975,2353,3529,91637,118390,27420650434002,980106715999,26440515732397),
  (951,975,3530,4705,59597,91636,27398004100404,989069428089,26408896137507),
  (951,975,3530,4705,91637,130150,27453542323326,992048223055,26461317025900),
  (951,975,4706,7058,66065,109872,27608058566256,1008837083840,26599217316920),
  (951,975,4706,7058,109873,153680,27697068043680,1013807283828,26683260736047),
  (951,975,7059,9411,79007,128108,27462099365946,1026154386809,26435673724704),
  (951,975,7059,9411,128109,177210,27598042674258,1033767032414,26564261169300)
]

def slabs : List Slab := [
  (926,950,0,2361),
  (926,950,2362,4723),
  (926,950,4724,7085),
  (926,950,7086,9448),
  (951,975,0,1176),
  (951,975,1177,2352),
  (951,975,2353,3529),
  (951,975,3530,4705),
  (951,975,4706,7058),
  (951,975,7059,9411)
]

def xLo : Row → Nat
  | (_,_,_,_,x,_,_,_,_) => x

def insertRow (r : Row) : List Row → List Row
  | [] => [r]
  | x::xs => if xLo r ≤ xLo x then r::x::xs else x::insertRow r xs

def sortedRows := rows.foldr insertRow []

def margin : Row → Bool
  | (_,_,_,_,_,_,p,s,j) => s+j < p

def advance (a b d e pos : Nat) : Row → Nat
  | (aa,bb,dd,ee,x,y,_,_,_) =>
    if aa=a ∧ bb=b ∧ dd≤d ∧ e≤ee ∧ x≤pos then max pos (y+1) else pos

def coversX : Slab → Bool
  | (a,b,d,e) =>
    let h := 114*a-22*1275
    let lo := 10*d + max ((h+9)/10) ((h-9*d+1)/2)
    let hi := 10*e + 114*b-22*1275
    hi < sortedRows.foldl (advance a b d e) lo

def duplicateBound (a : Nat) := 7*1275+min 1275 (3*(1275-a)/2)

def complete : Nat → Nat → List Slab → Bool
  | a, d, [] => a == 976 ∧ d == 0
  | a, d, ((aa,b,dd,e) :: rest) =>
    a==aa && a≤b && d==dd && d≤e && e≤duplicateBound a &&
    if e==duplicateBound a then complete (b+1) 0 rest else complete a (e+1) rest

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem checkedCover :
    complete 926 0 slabs = true ∧ slabs.all coversX = true ∧ rows.all margin = true := by
  decide

/-- Two blocker inequalities and the count of allowed socket triples give
two lower bounds on the pair moment if every connected frame is blocked. -/
theorem blockedMoment {moment bad count9 count6 : Nat}
    (pairs : 150*count9 ≤ moment) (weighted : 420*count9 ≤ 2*moment + 3*bad)
    (projection : bad + 84*count6 = 84*count9) :
    max (150*count9) (84*count9+126*count6) ≤ moment := by omega

end WildNumber.JointSocketBands
