import MatchingCycles
import FrozenStats
import Factors

namespace WildRootedFive
open Finset WildExact WildAnchor WildAnchor.Alternating WildSieve

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def inner (f : V → V) (s : Finset V) := s.filter (fun x => f x ∈ s)
def family (f g : V → V) (r : V) := (univ.powersetCard 5).filter (fun s : Finset V =>
  r ∈ s ∧ 4 ≤ (inner f s).card ∧ 4 ≤ (inner g s).card)

omit [Fintype V] [Fintype W] in
theorem inner_map (w : V ≃ W) (f : V → V) (g : W → W) (h : ∀ x,w (f x)=g (w x))
    (s : Finset V) : inner g (s.map w.toEmbedding) = (inner f s).map w.toEmbedding := by
  ext y
  obtain ⟨x,rfl⟩ := w.surjective y
  simp [inner,← h x]

theorem family_map (w : V ≃ W) (f g : V → V) (F G : W → W)
    (hf : ∀ x,w (f x)=F (w x)) (hg : ∀ x,w (g x)=G (w x)) (r : V) :
    (family F G (w r)).card = (family f g r).card := by
  have eq : family F G (w r) = (family f g r).map w.finsetCongr.toEmbedding := by
    ext B
    obtain ⟨S,rfl⟩ := w.finsetCongr.surjective B
    rw [Finset.mem_map_equiv]
    simp only [Equiv.symm_apply_apply, family, mem_filter, mem_powersetCard, subset_univ,
      true_and, Equiv.finsetCongr_apply, card_map, inner_map w f F hf, inner_map w g G hg]
    have restore : (S.map w.toEmbedding).map w.symm.toEmbedding = S := w.finsetCongr.symm_apply_apply S
    simp [restore]
  rw [eq,card_map]

abbrev P := Point 8
def partner (p : Equiv.Perm (Fin 8)) (z : P) : P :=
  if z.2 then (p.symm z.1,false) else (p z.1,true)
def opposite := partner (Equiv.refl (Fin 8))

theorem chart_partner (g : Coloring 16 15) (c : Fin 15) (p : Equiv.Perm (Fin 8))
    (w : P ≃ Fin 16) (chart : ∀ i,g.paint (w (i,false)) (w (p i,true))=c)
    (x : P) : w (partner p x)=mate g c (w x) := by
  obtain ⟨i,b⟩ := x
  have forward (j : Fin 8) : w (p j,true) = mate g c (w (j,false)) := by
    apply g.proper (w (j,false))
    · exact w.injective.ne (by simp)
    · exact (mate_spec g c _).1
    · exact (chart j).trans (mate_spec g c _).2.symm
  cases b
  · exact forward i
  · have eq := congrArg (mate g c) (forward (p.symm i))
    rw [mate_involutive g c _,Equiv.apply_symm_apply] at eq
    exact eq.symm

def listed := cycleLists 8 2 8
theorem chart_table : listed.all (fun cs => (List.finRange 8).all fun i =>
    ((cyclePerm 8 cs) i).val==successor cs i.val)=true := by native_decide
theorem single_table : ∀ r : P,(family opposite opposite r).card=105 := by native_decide
theorem pair_table : listed.all (fun cs => decide (∀ r : P,
    5 ≤ (family opposite (partner (cyclePerm 8 cs)) r).card))=true := by native_decide

theorem color_incidences (g : Coloring 16 15) (a c : Fin 15) (ca : c≠a) (r : Fin 16) :
    (family (mate g a) (mate g a) r).card=105 ∧ 5≤(family (mate g a) (mate g c) r).card := by
  obtain ⟨cs,ord,w,A,B⟩ := charts_of_periods g a c (m:=8) (by decide) 2 (by decide)
    (min_two g a c ca) chart_table
  have ha := chart_partner g a (Equiv.refl _) w A
  have hb := chart_partner g c (cyclePerm 8 cs) w B
  obtain ⟨z,rfl⟩ := w.surjective r
  have one := family_map w opposite opposite _ _ ha ha z
  have two := family_map w opposite (partner (cyclePerm 8 cs)) _ _ ha hb z
  rw [one,two]
  exact ⟨single_table z, (of_decide_eq_true (List.all_eq_true.mp pair_table cs
    (cycle_member (by decide : 0<2) ord))) z⟩

end WildRootedFive
