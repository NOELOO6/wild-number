import PairSample
import RowTotals

namespace WildSieve.PairSample
open Finset TripleIncidence
variable {V C : Type} [LinearOrder V] [Fintype V] [Fintype C]

def classPrice (p : Price) (row : CutRow) (s m d : Nat) :=
  if row.forced≤s ∧ (s-row.forced)%2=0 then
    rowPrice p row.pairs ((s-row.forced)/2) (m-row.forced*d) else 0

def totalPrice (p : Price) (n u b z s m : Nat) :=
  let data := rowData n u b z
  ∑ i,(data i).colors*classPrice p (data i) s m (3*(u-1)/2)

theorem color_price (F : Factor V C) (B D : Finset V) (db : D⊆B) (rain : Rainbow F B)
    (K : Finset (Finset V)) (ku : K⊆Bᶜ.powersetCard 3) (cap : PairBound K 3)
    (m : Nat) (mk : m≤K.card) (s : Nat) (c : C) (p : Price) (pos : 0<p.denominator)
    (cost : Finset V → Nat) (law : ∀ X⊆Bᶜ,X.card=s → cost X≤p.top ∧
      p.denominator*cost X+p.slope*(remaining K X).card≤p.intercept)
    (ne : (candidates F c D Bᶜ s).Nonempty) :
    ∃ i,c∈classColors F B D i ∧ (∑ X∈candidates F c D Bᶜ s,cost X)≤
      classPrice p (rowData (Fintype.card C) Bᶜ.card B.card D.card i) s m (3*(Bᶜ.card-1)/2) := by
  classical
  let Q := Bᶜ
  let family := candidates F c D Q s
  let f := F.f c
  have ff : Function.Involutive f := F.invol c
  let R := forced f B D
  let P := lowerEnds f Q
  have valid (X) (h : X∈family) : X⊆Q ∧ X.card=s ∧ R⊆X ∧ Closed f (X\R) := by
    obtain ⟨sub,sz,cl⟩ := candidate_mem.mp h
    exact ⟨sub,sz,strip_fixed (F.invol c) db (disjoint_left.mpr (fun _ hx => mem_compl.mp (sub hx))) cl⟩
  obtain ⟨X,hx⟩ := ne
  obtain ⟨xq,xs,rx,cl⟩ := valid X hx
  obtain ⟨i,ic,er,ep⟩ := realized_class F c B D X rain db
    (disjoint_left.mpr (fun _ h => mem_compl.mp (xq h))) (candidate_mem.mp hx).2.2
  let row := rowData (Fintype.card C) Q.card B.card D.card i
  change R.card=row.forced at er
  change P.card=row.pairs at ep
  let k := (s-row.forced)/2
  have n := closed_size (F.invol c) (F.moving c) cl
  rw [card_sdiff rx,xs,er] at n
  have fit : row.forced≤s := er ▸ xs ▸ card_le_card rx
  have even : (s-row.forced)%2=0 := by omega
  have rq := rx.trans xq
  have list (S) (hs : S∈P.powersetCard k) : assemble f R S⊆Q ∧ (assemble f R S).card=s := by
    obtain ⟨sp,ss⟩ := mem_powersetCard.mp hs
    have left : S⊆Q := sp.trans (filter_subset _ _)
    have right : S.image f⊆Q := by
      rintro v hv
      obtain ⟨x,xx,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp (sp xx)).2.2
    have sep : Disjoint S (S.image f) := disjoint_left.mpr (fun v vs vf => by
      obtain ⟨y,ys,rfl⟩ := mem_image.mp vf
      have a := (mem_filter.mp (sp vs)).2.1
      change f y < f (f y) at a
      rw [ff y] at a
      exact (lt_asymm a (mem_filter.mp (sp ys)).2.1))
    have separate : Disjoint R (S∪S.image f) := disjoint_left.mpr (fun v vr vs => by
      obtain ⟨d,dd,eq⟩ := mem_image.mp (mem_sdiff.mp vr).1
      have vb : f v∈B := by rw [←eq,ff d]; exact db dd
      rcases mem_union.mp vs with v1|v2
      · exact mem_compl.mp ((mem_filter.mp (sp v1)).2.2) vb
      · obtain ⟨y,ys,fy⟩ := mem_image.mp v2
        exact mem_compl.mp (left ys) (by simpa only [←fy,ff y] using vb))
    refine ⟨union_subset rq (union_subset left right),?_⟩
    rw [assemble,card_union_of_disjoint separate,card_union_of_disjoint sep,card_image_of_injective _ (F.invol c).injective,ss,er]
    dsimp [k]; omega
  have cover : family⊆(P.powersetCard k).image (assemble f R) := by
    intro Y hy
    obtain ⟨yq,ys,ry,cy⟩ := valid Y hy
    let S := lowerEnds f (Y\R)
    have eq := recover_ends (F.invol c) (F.moving c) cy
    have len := closed_size (F.invol c) (F.moving c) cy
    rw [card_sdiff ry,ys,er] at len
    refine mem_image.mpr ⟨S,mem_powersetCard.mpr ⟨lower_mono f (sdiff_subset.trans yq),by dsimp [S,k,f]; omega⟩,?_⟩
    change R∪(lowerEnds f (Y\R)∪(lowerEnds f (Y\R)).image f)=Y
    rw [eq,union_sdiff_of_subset ry]
  have en := eligible Q R rq K ku cap
  have final := sample_price f (F.invol c) K (fun T h => (mem_powersetCard.mp (ku h)).2) R P
    (fun x h => (mem_filter.mp h).2.1) k (m-row.forced*(3*(Q.card-1)/2)) p pos
    (by rw [←er]; exact (Nat.sub_le_sub_right mk _).trans en) cost (fun S h => law _ (list S h).1 (list S h).2)
  rw [ep] at final
  refine ⟨i,ic,?_⟩
  change (∑ Y∈family,cost Y)≤classPrice p row s m _
  rw [classPrice,if_pos ⟨fit,even⟩]
  exact (sum_le_sum_of_subset_of_nonneg cover (by simp)).trans
    ((sum_image_le_of_nonneg (f:=cost) (by simp)).trans final)

theorem all_colors (F : Factor V C) (B D : Finset V) (db : D⊆B) (rain : Rainbow F B)
    (K : Finset (Finset V)) (ku : K⊆Bᶜ.powersetCard 3) (cap : PairBound K 3)
    (m : Nat) (mk : m≤K.card) (s : Nat) (p : Price) (pos : 0<p.denominator)
    (cost : Finset V → Nat) (law : ∀ X⊆Bᶜ,X.card=s → cost X≤p.top ∧
      p.denominator*cost X+p.slope*(remaining K X).card≤p.intercept) :
    (∑ X∈sides F D Bᶜ s,cost X)≤totalPrice p (Fintype.card C) Bᶜ.card B.card D.card s m := by
  classical
  let family c := candidates F c D Bᶜ s
  let H := sides F D Bᶜ s
  let data := rowData (Fintype.card C) Bᶜ.card B.card D.card
  let v i := classPrice p (data i) s m (3*(Bᶜ.card-1)/2)
  have cover (X) (hx : X∈H) : cost X≤∑ c : C,if X∈family c then cost X else 0 := by
    obtain ⟨c,h⟩ := side_mem.mp hx
    exact (show cost X=(if X∈family c then cost X else 0) by rw [if_pos h]).le.trans
      (single_le_sum (f:=fun c => if X∈family c then cost X else 0) (fun _ _ => Nat.zero_le _) (mem_univ c))
  have e := sum_le_sum cover
  rw [sum_comm] at e
  have eq (c) : H.filter (·∈family c)=family c := by
    ext X; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨side_mem.mpr ⟨c,h⟩,h⟩⟩
  simp_rw [←sum_filter,eq] at e
  have per (c) : (∑ X∈family c,cost X)≤∑ i : Fin 3,if c∈classColors F B D i then v i else 0 := by
    by_cases non : (family c).Nonempty
    · obtain ⟨i,inc,le⟩ := color_price F B D db rain K ku cap m mk s c p pos cost law non
      exact le.trans ((show v i=(if c∈classColors F B D i then v i else 0) by rw [if_pos inc]).le.trans
        (single_le_sum (f:=fun i => if c∈classColors F B D i then v i else 0) (fun _ _ => Nat.zero_le _) (mem_univ i)))
    · simp [not_nonempty_iff_eq_empty.mp non]
  apply e.trans ((sum_le_sum (s:=univ) (fun c _ => per c)).trans ?_)
  rw [sum_comm]
  simp only [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,Nat.cast_id,color_classes F B D rain db]
  exact le_rfl

end WildSieve.PairSample
