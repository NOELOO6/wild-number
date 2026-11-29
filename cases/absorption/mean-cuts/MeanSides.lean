import ColorSample
import SingleCuts
import WeightedLayouts
import FreeRootTriples

namespace WildSieve.MeanSides
open Finset PairSample LeafSieve
variable {n : Nat}
local notation "V" => Fin (n+1)
local notation "C" => Fin n
local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) := (inferInstance : LinearOrder (Fin m)).toDecidableEq

def rootPart (r : V) (j : Nat) : Finset V := if j%2=0 then ∅ else {r}
def frozen (B : Finset V) (r : V) (t j : Nat) :=
  if 2*j≤t then rootPart r j else B\rootPart r j

def frozenSize (b t j : Nat) := if 2*j≤t then j%2 else b-j%2

theorem root_sub (B : Finset V) (r : V) (rb : r∈B) (j : Nat) : rootPart r j⊆B := by
  unfold rootPart; split_ifs <;> simp_all

theorem frozen_size (B : Finset V) (r : V) (rb : r∈B) (t j : Nat) :
    (frozen B r t j).card=frozenSize B.card t j := by
  have s : (rootPart r j).card=j%2 := by unfold rootPart; split_ifs <;> simp_all
  simp only [frozen,frozenSize]; split_ifs <;> simp only [s,card_sdiff (root_sub B r rb j)]

theorem short_mem (F : Factor V C) (B : Finset V) (r : V) (rb : r∈B) (t j : Nat)
    (sz : Bᶜ.card=3*t) (X : Finset (Free B)) (h : X∈ordinaryScopes F B r j) :
    (shortSide t j X).map (emb B)∈sides F (frozen B r t j) Bᶜ (3*small t j) := by
  classical
  obtain ⟨D,choice,hit⟩ := (mem_gather _ _ _).mp h
  obtain ⟨sx,c,cl⟩ := pull_mem.mp hit
  have rx : r∉X.map (emb B) := fun h => mem_compl.mp (map_free _ _ h) rb
  have d : D=rootPart r j := by
    rcases (show D=∅ ∨ D={r} by simpa [ordinaryD] using choice) with rfl|rfl
    · rw [empty_union] at cl
      have parity := closed_size (F.invol c) (F.moving c) cl
      rw [card_map,sx] at parity
      rw [rootPart,if_pos (by omega)]
    · have parity := closed_size (F.invol c) (F.moving c) cl
      rw [←insert_eq,card_insert_of_not_mem rx,card_map,sx] at parity
      rw [rootPart,if_neg (by omega)]
  subst D
  refine side_mem.mpr ⟨c,candidate_mem.mpr ⟨map_free _ _,by rw [card_map,short_size t j ((Fintype.card_coe Bᶜ).trans sz) X sx],?_⟩⟩
  unfold frozen shortSide
  split_ifs with le
  · exact cl
  · rw [SingleLeaf.complement_map]
    have comp : (B\rootPart r j) ∪ (Bᶜ\X.map (emb B))=(rootPart r j∪X.map (emb B))ᶜ := by
      ext y
      by_cases yb : y∈B
      · have no : y∉X.map (emb B) := fun hy => mem_compl.mp (map_free _ _ hy) yb
        simp [yb,no]
      · have no : y∉rootPart r j := fun hy => yb (root_sub B r rb j hy)
        simp [yb,no]
    rw [comp]; exact SixCounts.closed_complement F c _ cl

def exterior (B X : Finset V) : Finset (Free B) := univ.filter (fun y => y.val∉X)

theorem exterior_map (B X : Finset V) : (exterior B X).map (emb B)=Bᶜ\X := by
  ext v
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    exact mem_sdiff.mpr ⟨y.property,(mem_filter.mp hy).2⟩
  · intro h
    obtain ⟨yq,yx⟩ := mem_sdiff.mp h
    exact mem_map.mpr ⟨⟨v,yq⟩,mem_filter.mpr ⟨mem_univ _,yx⟩,rfl⟩

theorem ext_of_map (B : Finset V) (X : Finset (Free B)) : exterior B (X.map (emb B))=Xᶜ := by
  apply map_injective (emb B); rw [exterior_map,SingleLeaf.complement_map]

theorem exterior_count (F : Factor V C) (B : Finset V) (r : V) (X : Finset V) :
    ((exterior B X).powersetCard 3∩ordinaryScopes F B r 1).card=(remaining (sides F {r} Bᶜ 3) X).card := by
  rw [RootLabelRegions.probe_count,exterior_map]
  congr 1
  ext T
  simp only [remaining,mem_filter,side_mem,candidate_mem]
  constructor
  · rintro ⟨c,sub,rest⟩
    exact ⟨⟨c,sub.trans sdiff_subset,rest⟩,disjoint_left.mpr (fun v xv tv => (mem_sdiff.mp (sub tv)).2 xv)⟩
  · rintro ⟨⟨c,sub,rest⟩,dis⟩
    exact ⟨c,(fun v tv => mem_sdiff.mpr ⟨sub tv,fun xv => disjoint_left.mp dis xv tv⟩),rest⟩

end WildSieve.MeanSides
