import TwoAxisRings

namespace WildRingParity.Stars
open WildSieve
abbrev Case := Fin 21
abbrev Sample := Fin 190

private def readTable (s : String) : Array (Array Nat) :=
  ((s.trim.splitOn "\n").map (fun row => ((row.splitOn " ").map String.toNat!).toArray)).toArray
def frames := readTable (include_str "star-frames.txt")
def samples := readTable (include_str "star-palettes.txt")

def code : V 7 → Nat
  | .inl b => b.toNat
  | .inr (i,b) => 2 + 2*i.val + b.toNat

def decode (n : Nat) : V 7 :=
  if n < 2 then axis (n%2==1) else pt ⟨((n-2)/2)%7,by omega⟩ (n%2==1)

def fixedRow : V 7 → V 7
  | .inl b => axis (!b)
  | .inr (i,b) => pt i (!b)

def partner (s : Sample) (i : Fin 7) (x : V 7) : V 7 :=
  decode (((samples[s.val]!)[i.val+1]! >>> (4*code x)) % 16)

def table (s : Sample) : C 7 → V 7 → V 7
  | none => fixedRow
  | some (i,false) => partner s i
  | some (i,true) => fun x => flipV (partner s i (flipV x))

def frame (s : Sample) : Case := ⟨(samples[s.val]!)[0]! % 21,by omega⟩
def firstOf (t : Case) : Sample := ⟨(frames[t.val]!)[0]! % 190,by omega⟩
def targets (t : Case) (i : Fin 7) := decode ((frames[t.val]!)[i.val+1]!)

private theorem legal : ∀ s : Sample,
    (∀ c x, table s c (table s c x)=x) ∧ (∀ c x, x≠table s c x) ∧
    (∀ x c d, table s c x=table s d x → c=d) ∧
    (∀ x y, x≠y → ∃ c, table s c x=y) := by native_decide

def palette (s : Sample) : Palette 7 where
  f := table s
  invol := (legal s).1
  moving := (legal s).2.1
  unique := fun x _ _ h => (legal s).2.2.1 x _ _ h
  edge := (legal s).2.2.2

def Fits (t : Case) (F : Palette 7) : Prop :=
  (∀ c x, F.f (flipC c) (flipV x) = flipV (F.f c x)) ∧
  (∀ i, F.f (some (i,false)) (axis false)=pt i false) ∧
  (∀ i, F.f none (pt i true)=pt i false) ∧
  (∀ i, F.f (some (i,false)) (axis true)=targets t i)

theorem fits (s : Sample) : Fits (frame s) (palette s) := by
  have all : ∀ s : Sample, Fits (frame s) (palette s) := by
    unfold Fits palette
    native_decide
  exact all s

/-- Every canonical signed star pair passing the parity check is realized by
a one-factorization of the complete graph with the specified involution. -/
theorem realizes (t : Case) : ∃ F : Palette 7, Fits t F := by
  have idx : ∀ t : Case, frame (firstOf t)=t := by native_decide
  exact ⟨palette (firstOf t),by simpa only [idx t] using fits (firstOf t)⟩

#print axioms realizes
end WildRingParity.Stars
