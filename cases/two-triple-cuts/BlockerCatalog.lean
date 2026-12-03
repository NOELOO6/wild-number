import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

namespace WildNineCatalog

/-- Bit i denotes the i-th triple in ascending order of its nine-bit socket mask. -/
def families : List Nat :=
  [0xfffffff00000000000000, 0xe39dff00003800701c7f, 0x3efffff000000000003ff, 0x7fff000000000fffff,
   0x7ffffff000000000005ff, 0x7ffffff00000000000cff, 0x7ffffff00000000001c7f, 0x7ffffff00000000002cbf,
   0x7ffffff0000000000333f, 0x7ffffff0000000000353f, 0x7ffffff00000000012cb7, 0x7ffffff00000000013337,
   0x7ffffff00000000013537, 0x7ffffff00000000015a57, 0x7ffffff0000000001d347, 0x7ffffff0000000003b323,
   0x3ffffff000000001005ff, 0x3efffff000008001005ff, 0xffffff00000000701c7f, 0x61ffff00000800137dff,
   0x3fffff00000044b12cb7, 0x3ffffff00000000300cff, 0x3ffffff00000000c0333f, 0x1ffffff00000000b02cbf,
   0x1e7bfff00005800b02cbf, 0xe3ffff00001800313cff, 0x3ffffff00000000d0353f, 0x3ffffff00000004c13337,
   0x3efffff00001800300cff, 0x3efffff00006000c0333f, 0x1ffffff00000000303cff, 0x1e7ffff0000000000ffff,
   0x1e7ffff00000800107dff, 0x1e7ffff00001800303cff, 0xffffff00000000313cff, 0xfbbfff00001800f11c7f,
   0xefffff00000000701fff, 0xefffff00000800701dff, 0xefffff00001800701cff, 0xebbfff00001800f11cff,
   0xe7ffff00001800703cff, 0xe7bfff00001800f03cff, 0x2fffff00000004b12fff, 0xe67bfdf0000f8cc13041f,
   0x9e7ffff00006000c0cf3f, 0x9e7ffff00006800d04d3f, 0x3ffffff00000001e07a1f, 0x3ffffff00000004b12cb7,
   0x3ffffff00000004d13537, 0x3ffffff00000005615a57, 0x3ffffff0000000741d347, 0x2e7bfff00007804310cff,
   0x1ffffff00000000107dff, 0x1ffffff00000000d04dff, 0x1ffffff00000045515557, 0x1ffffff0000004741d347,
   0x1efffff00000000107fff, 0x1efffff00000000303fff, 0x1efffff00000000b02fff, 0x1efffff00000000c0cfff,
   0x1efffff00000000d04fff, 0x1efffff00000800303dff, 0x1efffff00000800b02dff, 0x1efffff00000800d04dff,
   0x1efffff00001800b02cff, 0x163ffff00001800917dff, 0xffffff00000004b12cff, 0xffffff00000620781c7e,
   0xfbbfff00000801f31c7f, 0xefffff00000000313fff, 0xefffff00000800313dff, 0xe7ffff00000800317dff,
   0xe7ffff00000800707dff, 0xe3ffff0000000007ffff, 0xe39df8e3103e20781c7e, 0xa1ffff0000080027ffff,
   0x81ffff0000080067ffff, 0x7fffff00000000137dff, 0x7fffff00000004b12dff, 0x6fffff00000000137fff,
   0x6fffff00000804b12dff, 0x67ffff0000000013ffff, 0x67ffff00000800b17dff, 0x67bfff00000801f07dff,
   0x63ffff0000000017ffff, 0x27ffff00000000b1ffff, 0x23ffff0000000037ffff, 0x7bfff00000003f0ffff,
   0x3ffff0000000077ffff, 0x667ffff00005844132cbf, 0x627ffff000058440f2cbf, 0x5efffff0000080020bdff,
   0x5efffff00000800609dff, 0x5efffff00000800a0adff, 0x5efffff00000800c0cdff, 0x5efffff00000800e08dff,
   0x5efffff00000801e085ff, 0x5efffff00001800505cff, 0x5efffff00001800906cff, 0x5efffff00001800c0ccff,
   0x5efffff00001800d04cff, 0x5efffff0000600120b73f, 0x5efffff0000600130373f, 0x4efffff00002000313f7f,
   0x4efffff00002800313d7f, 0x3ffffff00000004f13c37, 0x3ffffff00000005715c57, 0x3ffffff00000005e17a17,
   0x3ffffff0000000751d547, 0x3ffffff0000000ec3b323, 0x3efffff00006800d0353f, 0x3efffff00026004c13337,
   0x3effdff00201840301cff, 0x3effdff04201840300cff, 0x323ffff00001804893fff, 0x2e7ffff00001800523dff,
   0x2e7ffff00005804312cff, 0x267ffff00005804132dff, 0x267bfff0000f80c1305ff, 0x1ffffff00000001e0b73f,
   0x1ffffff00000044515d77, 0x1ffffff0000004541d757, 0x1e7ffff00006000c0cfff, 0x1e7ffff00006800d04dff,
   0x163ffff00003801907dff, 0x123ffff0000180089ffff, 0xffffff00000004d24dff, 0xfbbfff00000003f71c7f,
   0xefffff00000004d24fff, 0xefffff00000804d24dff, 0xefffff00001804b12cff, 0xebbfff00000801f31dff,
   0xe7ffff0000000031ffff, 0xe7ffff0000000070ffff, 0x7fffff00000000b17dff, 0x6fffff00000000b17fff,
   0x61f3ff00190832137bff, 0xe67bfff0000f84c1304bf, 0xe67bfdf000078cc330c3f, 0xdefffff0000080200f9ff,
   0xdefffff0000080220b9ff, 0xdefffff000008026099ff, 0xdefffff00000802a0a9ff, 0xdefffff00000802c0c9ff,
   0xdefffff000018011074ff, 0xdefffff0000180120b4ff, 0xdefffff0000180140d4ff, 0xdefffff000018015054ff,
   0xdefffff000018016094ff, 0xdefffff000018019064ff, 0xdefffff00001801a0a4ff, 0xdefffff00001801c0c4ff,
   0xdefffff0000180300f0ff, 0xdefffff0000180340d0ff, 0xdefffff0000180380e0ff, 0xdefffff00003800b02c7f,
   0xdefffff00003800c0cc7f, 0xdefffff00003800d04c7f, 0xdefffff0000380190647f, 0xdefffff00003801a0a47f,
   0xdefffff0000380380e07f, 0xdefffff00005800c0ccbf, 0xdefffff00005800d04cbf, 0xdefffff000058015054bf,
   0xdefffff000058016094bf, 0xdefffff0000600160973f, 0xdefffff00006800e08d3f, 0xdefffff00006802c0c93f,
   0xcefffff00004040701fbf, 0xcefffff00004840701dbf, 0xcefffff00006040701f3f, 0xcefffff00006840701d3f,
   0xcefffff00024040701fb7, 0xcefffff00024840701db7, 0xcefffff00026040701f37, 0xcefffff00026840701d37,
   0xae7ffff000098083134ff, 0xae7ffff000098087034ff, 0x8e7ffff00006804d24d7f, 0x8e7ffff00006804f04d7f,
   0x8e7ffff00006844d24d3f, 0x8e7ffff00006844f04d3f, 0x8e3ffff00026804d24d7f, 0x667ffff00005845522cbf,
   0x4efffff00001000137eff, 0x4efffff00001004d24eff, 0x4efffff00001804d24cff, 0x4efffff00003000137e7f,
   0x4efffff00004040313fbf, 0x4efffff00004040703fbf, 0x4efffff00004840313dbf, 0x4efffff00004840703dbf,
   0x4efffff00006040313f3f, 0x4efffff00006040703f3f, 0x4efffff00006840313d3f, 0x4efffff00006840703d3f,
   0x4efffff00024040313fb7, 0x4efffff00025840313cb7, 0x4efffff00026040313f37, 0x4efffff00026840313d37,
   0x4efffff00027840313c37, 0x4ebbfff00006801333d7f, 0x46fffff00001040137eff, 0x46fffff00005040137ebf,
   0x46fffff00025840137cb7, 0x3ffffff00000005f17c17, 0x3ffffff0000000771dc47, 0x3ffffff0000000de37a13,
   0x3ffffff0000000eb3aca3, 0x3ffffff0000000ed3b523, 0x3effdff002008c0301dff, 0x3effdff00202880301dff,
   0x3effdff006008c0101dff, 0x3effdff042008c0300dff, 0x3effdff04202880300dff, 0x3effdff044008c0500dff,
   0x3effdff046008c0100dff, 0x3739fff00049884d1357f, 0x2e7ffff00000800257fff, 0x2e7ffff00000800647fff,
   0x2e7ffff00004804526dff, 0x2e7ffff00004804706dff, 0x2e7ffff00005804522dff, 0x2e7ffff00006804524dff,
   0x2e7ffff00006804704dff, 0x2e7bfff00006801315dff, 0x2e7bfff00006805314dff, 0x2e7bfff0000f804130dff,
   0x2e7bfff0000f804520dff, 0x267ffff0000100413bfff, 0x267ffff00001805523dff, 0x267ffff00005805522dff,
   0x267ffff0000680c134dff, 0x267ffff0000780c130dff, 0x227ffff000058040f2fff, 0x1ffffff00000044117df7,
   0x1ffffff0000004441df77, 0x1ffffff00000044d14df7, 0x1ffffff00000045619777, 0x1ffffff000000ce639a63,
   0x1ffffff000000cea3aaa3, 0x1fbbfff00006801323cff, 0x1fbbfff00020801f30cff, 0x1fbbfff00022801f20cff,
   0x1fbbfff00223800f02cbf, 0x1efffff00006000d07f3f, 0x1efffff00006000f03f3f, 0x1efffff00006001e0b73f,
   0x1efffff00006800f03d3f, 0x1e7bfff00006801307dff, 0x1e7bfdf0422a845515557, 0x181ffff00000801e3ffff,
   0x16bbfff00009808d15dff, 0x163ffff00003805323dff, 0x103ffff0000380388ffff, 0xffffff00000044d26dbf,
   0xffffff00000620393cfe, 0xfbbfff00004801b33cff, 0xfbbfff00006801333cff, 0xefffff00000004c6cfff,
   0xefffff00004040b13fbf, 0xefffff00004040f03fbf, 0xefffff00004840b13dbf, 0xefffff00004840f03dbf,
   0xefffff00006040f03f3f, 0xefffff00006840f03d3f, 0xe7ffff00004804d26dff, 0xe7ffff00004804f06dff,
   0xe7ffff00006804d24dff, 0xe7ffff00006804f04dff, 0x7fffff00000001f07dff, 0x7fffff00000005723dff,
   0x7fffff00000045723cff, 0x7bbfff00001888f15d7f, 0x6fffff00000001f07fff, 0x6fffff00000005723fff,
   0x6fffff0000000dec87ff, 0x6fffff00000805723dff, 0x6fffff00001040337eff, 0x6fffff00001040b17eff,
   0x67ffff00000001f0ffff, 0x67ffff0000100433bfff, 0x3bbfff00002047763cff, 0x2bbfff00002007763fff,
   0x7ffff00000001f3ffff]

private def sockets := List.range 9
private def weight (t : Nat) := (sockets.filter fun i => t.testBit i).length
private def triples := (List.range 512).filter fun t => weight t == 3
private def pairs := (List.range 512).filter fun t => weight t == 2
private def blocks (f : Nat) := (triples.zipIdx.filter fun p => f.testBit p.2).map Prod.fst
private def pairDegrees (ts : List Nat) := pairs.map fun p =>
  (ts.filter fun t => (p &&& t) == p).length

private def moment (ds : List Nat) (k : Nat) := (ds.map fun d => d.choose k).sum

/-- The independent search identifies every minimal cover under the cap.
Here Lean checks the obstruction statistics of each published representative. -/
theorem catalog_bounds : families.all (fun f =>
    let ts := blocks f
    let ds := pairDegrees ts
    decide (150 ≤ moment ds 2 ∧ 90 ≤ moment ds 3 ∧
      (ts.length ≤ 41 → 6 ≤ (ds.filter (fun d => 5 ≤ d)).length) ∧
      (ts.length ≠ 40 → 168 ≤ moment ds 2) ∧
      420 ≤ 2*moment ds 2 + 3*ts.length)) = true := by native_decide

theorem catalog_size : families.length = 285 ∧
    (families.filter fun f => (blocks f).length ≤ 41).length = 137 := by native_decide

/-- The only minimal family through size 42 with second moment below 168
is the even-intersection family of a four-set. -/
theorem exceptional : families.all (fun f =>
    let ts := blocks f
    decide (168 ≤ moment (pairDegrees ts) 2) ||
      (List.range 512).any (fun a => weight a == 4 &&
        triples.all (fun t => ts.contains t == (weight (t &&& a) % 2 == 0)))) = true := by
  native_decide

/-- Summing these two tangent bounds over the 36 pairs extends the
order-two and order-three moment tests beyond the catalog. -/
theorem single_pair : ∀ d : Fin 8, 3*d.val ≤ d.val.choose 2+6 ∧
    3*d.val ≤ d.val.choose 3+8 := by decide

theorem large_moments (b p₂ p₃ : Nat) (two : 9*b ≤ p₂+216)
    (three : 9*b ≤ p₃+288) (large : 42 ≤ b) :
    150≤p₂ ∧ 90≤p₃ ∧ 420≤2*p₂+3*b := by omega

#print axioms catalog_bounds
#print axioms single_pair
#print axioms large_moments
end WildNineCatalog
