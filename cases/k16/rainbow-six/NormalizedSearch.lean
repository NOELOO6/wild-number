import CanonicalBase
import RelabelBounds
import UniversalLower

namespace WildSixShapes
open Finset WildExact

def firstSix : V ↪ Fin 16 := Fin.castLEEmb (by decide)

def named (g : Coloring 16 15) (k : Fin 4) :=
  ∀ i j : V, i ≠ j → g.paint (firstSix i) (firstSix j) = canonical k {i,j}

private def newNames (g : Coloring 16 15) (p : Equiv.Perm (Fin 16)) (q : Equiv.Perm (Fin 15)) :
    Coloring 16 15 where
  paint x y := q.symm (g.paint (p x) (p y))
  symm x y := congrArg q.symm (g.symm (p x) (p y))
  proper x y z xy xz eq := p.injective (g.proper (p x) (p y) (p z)
    (p.injective.ne xy) (p.injective.ne xz) (q.symm.injective eq))

/-- Closing the rich six-sets and the four exactly initialized search
problems proves the conjecture for every minimum proper coloring of K16. -/
theorem exact_from_four_bases
    (rich : ∀ (g : Coloring 16 15) (s : V ↪o Fin 16),
      14 ≤ (univ.filter (fun c => 0 < (fiber (restriction g s) c).card)).card → Upper g 10)
    (settled : ∀ (k : Fin 4) (h : Coloring 16 15), named h k → Upper h 10)
    (g : Coloring 16 15) : Exact g 10 := by
  apply exact_of_upper _ (fun _ => even_lower (by decide) g)
  obtain ⟨s,_,_,many|⟨k,p,q,hp⟩⟩ := canonical_start g 0
  · exact rich g s many
  obtain ⟨move,acts⟩ := palette_permutation (fun v : V => firstSix v) (fun v => s (p v)) (by
    intro a b
    simp only [EmbeddingLike.apply_eq_iff_eq,Equiv.apply_eq_iff_eq])
  let h := newNames g move q
  apply upper_of_relabel g h move q (fun a b _ => (q.apply_symm_apply (g.paint (move a) (move b))).symm)
  apply settled k h
  intro i j ne
  have edge : ({i,j} : Edge) ∈ edges := mem_powersetCard.mpr ⟨subset_univ _,card_pair ne⟩
  have col := hp {i,j} edge
  rw [Finset.map_insert,Finset.map_singleton,label_pair] at col
  change q.symm (g.paint (move (firstSix i)) (move (firstSix j))) = canonical k {i,j}
  rw [acts,acts]
  apply q.injective
  exact (q.apply_symm_apply _).trans col.symm

#print axioms exact_from_four_bases
end WildSixShapes
