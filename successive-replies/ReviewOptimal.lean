import ReviewSingle

/- The one-point loss cannot be removed throughout the stated range
of arbitrary supports. No assumption of P7, including in the example.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Palette
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ} (P : Palette α m)

theorem no_special :
    ∃ W ⊆ P.U, W.card = 108*m+1 ∧ ∀ i, ¬ P.A i ⊆ W := by
  have pos := P.pos
  have sz := P.size
  obtain ⟨U,uv,cu⟩ := exists_subset_card_eq (s:=P.U) (n:=108*m+2) (by omega)
  by_cases h : ∃ i, P.A i ⊆ U
  · obtain ⟨i,ii⟩ := h
    obtain ⟨x,xi⟩ := card_pos.mp (show 0 < (P.A i).card by rw [P.half]; omega)
    refine ⟨U.erase x, (erase_subset _ _).trans uv, ?_, ?_⟩
    · rw [card_erase_of_mem (ii xi)]
      omega
    intro j jj
    have ij := P.unique_special cu.le ii (jj.trans (erase_subset _ _))
    subst j
    exact notMem_erase x U (jj xi)
  obtain ⟨W,wu,cw⟩ := exists_subset_card_eq (s:=U) (n:=108*m+1) (by omega)
  exact ⟨W,wu.trans uv,cw,fun i iw => h ⟨i,iw.trans wu⟩⟩

theorem single_optimal :
    ∃ Y : Finset α, Y.card ≤ 216*m+2 ∧ Y.card ≤ 220*m ∧
      Resiste (P.Broad Y (12*m-2)) (92*m) ∧ ¬Resiste (P.Broad Y (12*m-1)) (92*m) := by
  classical
  have pos := P.pos
  obtain ⟨W,wu,cw,none⟩ := P.no_special
  have valid (i : α) (hi : i ∈ W) : Valid m P.U P.A (W.erase i) :=
    .inl ⟨(erase_subset _ _).trans wu,by rw [card_erase_of_mem hi]; omega,
      fun j g => none j (g.trans (erase_subset _ _))⟩
  have choosePoint (i : α) (hi : i ∈ W) : ∃ x, x ∈ P.petal (W.erase i) := by
    have := P.total _ (valid i hi)
    rw [card_erase_of_mem hi] at this
    exact card_pos.mp (by omega)
  have ex (i : α) : ∃ x, i ∈ W → x ∈ P.petal (W.erase i) := by
    by_cases h : i ∈ W
    · obtain ⟨x,g⟩ := choosePoint i h
      exact ⟨x,fun _ => g⟩
    exact ⟨i,fun h' => (h h').elim⟩
  choose x hx using ex
  let Y := W ∪ W.image x
  have ny : Y.card ≤ 216*m+2 := by
    have := card_union_le W (W.image x)
    have : (W.image x).card ≤ W.card := card_image_le
    unfold Y
    omega
  have sy : Y.card ≤ 220*m := by omega
  refine ⟨Y,ny,sy,(P.single_threshold sy).1,?_⟩
  intro res
  have sz := P.size
  obtain ⟨F,⟨⟨B,h,rfl⟩,wide⟩,dis⟩ := res (P.U \ W)
    (by rw [card_sdiff_of_subset wu]; omega)
  have bw : B ⊆ W := by
    intro i ib
    by_contra no
    exact disjoint_left.mp dis (mem_union_left _ ib) (mem_sdiff.mpr ⟨(P.basic h).1 ib,no⟩)
  have cb : B.card=108*m := by
    rcases h with ord|⟨j,rfl⟩
    · exact ord.2.1
    exact (none j bw).elim
  obtain ⟨i,g⟩ := card_pos.mp (show 0 < (W \ B).card by rw [card_sdiff_of_subset bw]; omega)
  obtain ⟨iw,ib⟩ := mem_sdiff.mp g
  have sub : B ⊆ W.erase i := fun j jb => mem_erase.mpr ⟨fun e => ib (e ▸ jb),bw jb⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem iw]; omega)
  have xp : x i ∈ P.petal B := by rw [eq]; exact hx i iw
  have ext : (B ∪ P.petal B) \ Y ⊆ (P.petal B).erase (x i) := by
    intro y hy
    obtain ⟨member,miss⟩ := mem_sdiff.mp hy
    have xY : x i ∈ Y := mem_union_right _ (mem_image_of_mem x iw)
    exact mem_erase.mpr ⟨fun e => miss (e.symm ▸ xY),
      (mem_union.mp member).resolve_left (fun g => miss (mem_union_left _ (bw g)))⟩
  have n := card_le_card ext
  rw [card_erase_of_mem xp] at n
  have := P.total B h
  omega

#print axioms single_optimal
end Escape.Palette
