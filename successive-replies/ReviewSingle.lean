import ReviewMarked
import ReviewSharp

/- The sharp loss for arbitrary supports is only one point.
The count of disjoint petals uses EscapeFan.mass by pesos_lean.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Palette
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ} (P : Palette α m)
variable {V R W L Z Y : Finset α}

theorem one_loss (cost : Z.card ≤ 92*m)
    (space : 108*m+1 ≤ (P.U \ Z).card) (ny : Y.card ≤ 220*m) :
    ∃ F ∈ P.H, Disjoint F Z ∧ 12*m ≤ (F \ Y).card+1 := by
  classical
  have pos := P.pos
  let V := P.U \ Z
  obtain ⟨M,mark,cm⟩ := exists_subset_card_eq (s:=V \ Y) (n:=min 13 (V \ Y).card)
    (min_le_right _ _)
  have mv : M ⊆ V := mark.trans sdiff_subset
  have mu : M ⊆ P.U := mv.trans sdiff_subset
  obtain ⟨W,wv,cw,mw,L,lw,len,cap,ok⟩ := P.marked_pool mv (by omega) cost space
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
  let b := if M.card=13 then 14 else 2
  have bill : (Y \ P.U).card < B.card*b := by
    have cy := card_sdiff_add_card_inter Y P.U
    by_cases h : M.card=13
    · simp only [b,ite_eq_left h]
      omega
    simp only [b,ite_eq_right h]
    have vc := card_sdiff_add_card_inter V Y
    have small : V ∩ Y ⊆ Y ∩ P.U := fun _ h => mem_inter.mpr
      ⟨(mem_inter.mp h).2,(mem_sdiff.mp (mem_inter.mp h).1).1⟩
    have := card_le_card small
    change 220*m < V.card+2*(L.card-(Z \ P.U).card)-12 at cap
    omega
  have ex : ∃ i ∈ B, (p i ∩ (Y \ P.U)).card < b := by
    by_contra! no
    exact bill.not_ge ((lowerSum no).trans (mass bd (Y \ P.U)))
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
  by_cases h : M.card=13
  · have low : 12 ≤ (M.erase i).card := by
      by_cases a : i ∈ M
      · rw [card_erase_of_mem a]; omega
      rw [erase_eq_of_notMem a,h]; omega
    simp only [b,ite_eq_left h] at loss
    omega
  simp only [b,ite_eq_right h] at loss
  omega

theorem single_threshold (ny : Y.card ≤ 220*m) :
    Resiste (P.Broad Y (12*m-2)) (92*m) ∧
    (∀ Z : Finset α, Z.card ≤ 92*m →
      (∀ F ∈ P.Broad Y (12*m-2), ¬Disjoint F Z) →
      Z.card = 92*m ∧ Z ⊆ P.U) ∧
    ((∃ F ∈ P.H, (F \ Y).card ≤ 12*m-2) →
      ∃ Z : Finset α, Z.card = 92*m ∧ Z ⊆ P.U ∧
      ∀ F ∈ P.Broad Y (12*m-2), ¬Disjoint F Z) := by
  apply P.exact_threshold
  intro Z c s
  obtain ⟨F,f,d,h⟩ := P.one_loss c s ny
  have := P.pos
  exact ⟨F,f,d,by omega⟩

#print axioms one_loss
#print axioms single_threshold
end Escape.Palette
