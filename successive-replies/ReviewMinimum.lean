import ReviewStrict

/- The support-size threshold for width 12m is exactly 208m over all palettes.
The count of disjoint petals uses EscapeFan.mass by pesos_lean.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Palette
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ} (P : Palette α m)
variable {V R W L Z Y : Finset α}

theorem full_strict (cost : Z.card < 92*m)
    (space : 108*m+1 ≤ (P.U \ Z).card) (ny : Y.card ≤ 208*m) :
    ∃ F ∈ P.H, Disjoint F Z ∧ 12*m ≤ (F \ Y).card := by
  classical
  have pos := P.pos
  let V := P.U \ Z
  obtain ⟨M,mark,cm⟩ := exists_subset_card_eq (s:=V \ Y) (n:=min 13 (V \ Y).card)
    (min_le_right _ _)
  have mv : M ⊆ V := mark.trans sdiff_subset
  have mu : M ⊆ P.U := mv.trans sdiff_subset
  obtain ⟨W,wv,cw,mw,L,lw,len,cap,ok⟩ := P.strict_pool mv (by omega) cost space
  let p := fun i => P.petal (W.erase i)
  have wu := wv.trans (show P.U \ Z ⊆ P.U from sdiff_subset)
  have di : (L : Set α).PairwiseDisjoint p := P.deletion_disjoint wu cw lw
  let B := L.filter (fun i => Disjoint (p i) Z)
  let N := L.filter (fun i => ¬ Disjoint (p i) Z)
  have small : N.card ≤ (Z \ P.U).card := by
    have nd : (N : Set α).PairwiseDisjoint p :=
      fun _ hi _ hj ne => di (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne
    have low : ∀ i ∈ N, 1 ≤ (p i ∩ (Z \ P.U)).card := by
      intro i hi
      obtain ⟨il,fail⟩ := mem_filter.mp hi
      obtain ⟨x,g,h⟩ := not_disjoint_iff.mp fail
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨g,mem_sdiff.mpr
        ⟨h,disjoint_left.mp (P.dis _ (ok i il)) g⟩⟩⟩
    simpa using (lowerSum low).trans (mass nd (Z \ P.U))
  have eq : B.card+N.card=L.card := card_filter_add_card_filter_not _
  have bd : (B : Set α).PairwiseDisjoint p :=
    fun _ hi _ hj ne => di (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne
  have cy := card_sdiff_add_card_inter Y P.U
  have vc := card_sdiff_add_card_inter V Y
  have ss : V ∩ Y ⊆ Y ∩ P.U := fun _ h => mem_inter.mpr
    ⟨(mem_inter.mp h).2,(mem_sdiff.mp (mem_inter.mp h).1).1⟩
  have sz := card_le_card ss
  change 208*m < V.card+(L.card-(Z \ P.U).card) at cap
  have pick (D : Finset α) (db : D ⊆ B) {t : ℕ} (bill : (Y \ P.U).card < D.card*t) :
      ∃ i ∈ D, (p i ∩ (Y \ P.U)).card < t := by
    have dd : (D : Set α).PairwiseDisjoint p :=
      fun _ hi _ hj ne => bd (db hi) (db hj) ne
    by_contra! no
    exact bill.not_ge ((lowerSum no).trans (mass dd (Y \ P.U)))
  have ex : ∃ i ∈ B, (p i ∩ (Y \ P.U)).card ≤ (M.erase i).card := by
    by_cases h : M.card=13
    · obtain ⟨i,hi,small⟩ := pick B (Subset.refl _) (t:=13) (by omega)
      refine ⟨i,hi,?_⟩
      by_cases a : i ∈ M
      · rw [card_erase_of_mem a]; omega
      rw [erase_eq_of_notMem a,h]; omega
    by_cases zero : M.card=0
    · obtain ⟨i,hi,small⟩ := pick B (Subset.refl _) (t:=1) (by omega)
      exact ⟨i,hi,by omega⟩
    obtain ⟨j,jm⟩ := card_pos.mp (show 0 < M.card by omega)
    have low : B.card ≤ (B.erase j).card+1 := by
      by_cases a : j ∈ B
      · rw [card_erase_of_mem a]; omega
      rw [erase_eq_of_notMem a]; omega
    obtain ⟨i,hi,small⟩ := pick (B.erase j) (erase_subset _ _) (t:=2) (by omega)
    obtain ⟨ne,ib⟩ := mem_erase.mp hi
    have := card_pos.mpr (show (M.erase i).Nonempty from ⟨j,mem_erase.mpr ⟨ne.symm,jm⟩⟩)
    exact ⟨i,ib,by omega⟩
  obtain ⟨i,hi,loss⟩ := ex
  obtain ⟨il,iz⟩ := mem_filter.mp hi
  have off : Disjoint (p i) P.U := P.dis _ (ok i il)
  have total := P.total _ (ok i il)
  rw [card_erase_of_mem (lw il)] at total
  have cp : (p i).card=12*m := by unfold p; omega
  have wz : W.erase i ⊆ P.U \ Z := (erase_subset _ _).trans wv
  refine ⟨W.erase i ∪ p i,⟨_,ok i il,rfl⟩,
    disjoint_union_left.mpr ⟨sdiff_disjoint.mono_left wz,iz⟩,?_⟩
  have sub : M.erase i ∪ (p i \ (Y \ P.U)) ⊆ (W.erase i ∪ p i) \ Y := by
    intro x h
    rcases mem_union.mp h with h|h
    · obtain ⟨ne,xm⟩ := mem_erase.mp h
      exact mem_sdiff.mpr ⟨mem_union_left _ (mem_erase.mpr ⟨ne,mw xm⟩),
        (mem_sdiff.mp (mark xm)).2⟩
    obtain ⟨xp,h⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_union_right _ xp,fun xy =>
      h (mem_sdiff.mpr ⟨xy,disjoint_left.mp off xp⟩)⟩
  have ds : Disjoint (M.erase i) (p i \ (Y \ P.U)) :=
    (off.symm.mono_left ((erase_subset _ _).trans mu)).mono_right sdiff_subset
  have n := card_le_card sub
  rw [card_union_of_disjoint ds] at n
  have := card_sdiff_add_card_inter (p i) (Y \ P.U)
  omega

theorem standard_width (ny : Y.card ≤ 208*m) :
    Resiste (P.Broad Y (12*m-1)) (92*m) := by
  intro Z c
  have sz := P.size
  have a := card_sdiff_add_card_inter P.U Z
  have := card_le_card (show P.U ∩ Z ⊆ Z from inter_subset_right)
  obtain ⟨F,f,d,h⟩ := P.full_strict c (by omega) ny
  have := P.pos
  exact ⟨F,⟨f,by omega⟩,d⟩

theorem precise_threshold (pos : 0 < m) :
    ∃ Q : Palette (Design.World m) m, Q.AnchoredLoss ∧ ¬P7 Q.H ∧
      ∀ Y : Finset (Design.World m), Y.card ≤ 208*m →
        Resiste (Q.Broad Y (12*m-1)) (92*m) := by
  obtain ⟨Q,_,_,h,n⟩ := anchored_example pos
  exact ⟨Q,h,n,fun _ y => Q.standard_width y⟩

#print axioms standard_width
#print axioms precise_threshold
end Escape.Palette
