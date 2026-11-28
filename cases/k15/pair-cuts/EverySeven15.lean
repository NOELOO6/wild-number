import OneSided15

namespace EverySeven15
open Endgame OneSided15
set_option maxHeartbeats 0
set_option maxRecDepth 200000

structure Profile where
  doubles : Nat
  rootA : Nat
  rootB : Nat
  internal : Nat

def profiles := ([3,4] : List Nat).flatMap fun d =>
  (List.range 4).flatMap fun a => (List.range 4).flatMap fun c =>
    ((List.range (d+1)).filter (fun k => a ≤ c && 3 ≤ a+c && k ≤ a &&
      a+c+2*(d-k) ≤ 9)).map (fun k => Profile.mk d a c k)

def mult (v : Profile) (sig : Nat) : Nat :=
  match sig with
  | 0 => v.doubles
  | 4097 => v.rootA
  | 4104 => v.rootB
  | 513 => 3-v.rootA
  | 72 => 3-v.rootB
  | 576 => v.internal
  | 8192 => v.doubles-v.internal
  | 64 => v.rootB-v.internal
  | 512 => v.rootA-v.internal
  | 4096 => 9-v.rootA-v.rootB-2*(v.doubles-v.internal)
  | _ => 0

def sizeCap (v : Profile) := 33+2*v.doubles+v.rootA-v.rootB

structure SubsetPrice where
  r : Rule
  signature : Array Int

def subsetPrices := (numericRows (include_str "every-seven-coarse.txt")).map fun row =>
  SubsetPrice.mk ⟨row[0]!.toNat, (row.extract 1 5).map Int.toNat, 0, row[5]!.toNat,
    row.extract 6 21⟩ (row.extract 21 35)

def individualPrices := readPrices (include_str "every-seven-ind.txt")

def signatureBudget (v : Profile) (c : Array Int) : Int :=
  (signatures.zipIdx.map (fun (s,i) => (mult v s : Int)*c[i]!)).sum

def subsetTest (v : SubsetPrice) (p : Pairing) : Bool := Id.run do
  let m := edgeSet p
  if !rootSafe m then return true
  let s := ((p.map (fun (a,b) => orbit a b)).filter (· < 5)).foldl
    (fun k i => k + (1 <<< (3*i))) 0
  let k := signatures.idxOf s
  if k == signatures.length then return false
  let r := v.r
  let bill := (p.map (fun (a,b) => priceFor r a b)).sum+v.signature[k]!
  return decide (((r.denominator * weighted r (((1 <<< r.size)-1) <<< 7) (marks false m) : Nat) : Int) ≤ bill)

theorem subset_matching_bounds : subsetPrices.all (fun r =>
    (rows r.r.size).all (subsetTest r)) = true := by native_decide

theorem individual_matching_bounds : ExteriorWeights15.walk
    (matchingTest individualPrices) 8 ExteriorWeights15.startingOrder [] = true := by native_decide

def subsetExcludes (v : Profile) (b : Array Nat) (price : SubsetPrice) : Bool := Id.run do
  let r := price.r
  let budget := (edges.map (fun (a,c) => priceFor r a c)).sum + signatureBudget v price.signature
  return (List.range 512).any fun s => number s == r.size &&
    decide (budget < ((r.denominator*(b.toList.map (fun t => r.w[number (s &&& t)]!)).sum : Nat) : Int))

def individualExcludes (v : Profile) (b : Array Nat) (r : Price) : Bool :=
  let budget := (edges.map (fun (a,c) => r.edge[orbit a c]!)).sum + signatureBudget v r.signature
  let loss : Nat := (b.toList.map (fun t => r.weight[indices[t]!]!)).sum
  decide (budget < (loss : Int))

theorem every_profile : profiles.length = 14 ∧
    individualPrices.all (fun r => r.label == 0 && r.absent == 0) = true ∧
    profiles.all (fun v => sizeCap v ≤ 41 && BlockCatalogue.catalogue.all (fun b =>
      b.size > sizeCap v || subsetPrices.any (subsetExcludes v b) ||
        individualPrices.any (individualExcludes v b))) = true := by native_decide

#print axioms every_profile
#print axioms subset_matching_bounds
#print axioms individual_matching_bounds
end EverySeven15
