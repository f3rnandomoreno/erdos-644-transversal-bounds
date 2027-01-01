import EscapeExample

/- A deletion family for the separation example.
Independent review by OpenAI Codex revision_ternas, R9.
Research directed by Fernando Moreno Ruiz. -/
namespace Escape.Palette
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ} (P : Palette α m)
variable {V R W L Z Y : Finset α}

theorem unique_special (small : W.card ≤ 108*m+2)
    {i j : Idx} (a : P.A i ⊆ W) (b : P.A j ⊆ W) : i = j := by
  by_contra ne
  have pos := P.pos
  have h := card_le_card (union_subset a b)
  rw [P.dist i j ne] at h
  omega

theorem deletion_pool (cost : Z.card ≤ 92*m) (space : 108*m+1 ≤ (P.U \ Z).card) :
    ∃ W ⊆ P.U \ Z, W.card = 108*m+1 ∧ ∃ L ⊆ W,
      16*m+1+(Z \ P.U).card ≤ L.card ∧
      ∀ i ∈ L, Valid m P.U P.A (W.erase i) := by
  have pos := P.pos
  have zi := card_sdiff_add_card_inter Z P.U
  rw [inter_comm Z P.U] at zi
  have zu := card_sdiff_add_card_inter P.U Z
  rw [P.size] at zu
  have sufficient : ∃ W ⊆ P.U \ Z, W.card = 108*m+1 ∧
      (1 < (Z \ P.U).card → ∀ i, ¬ P.A i ⊆ W) := by
    by_cases large : 1 < (Z \ P.U).card
    · obtain ⟨U,uv,cu⟩ := exists_subset_card_eq (s := P.U \ Z) (n := 108*m+2) (by omega)
      by_cases h : ∃ i, P.A i ⊆ U
      · obtain ⟨i,ii⟩ := h
        obtain ⟨x,xi⟩ := card_pos.mp (show 0 < (P.A i).card by rw [P.half]; omega)
        refine ⟨U.erase x, (erase_subset _ _).trans uv, ?_, ?_⟩
        · rw [card_erase_of_mem (ii xi)]
          omega
        intro _ j jj
        have ij := P.unique_special cu.le ii (jj.trans (erase_subset _ _))
        subst j
        exact notMem_erase x U (jj xi)
      obtain ⟨W,wu,cw⟩ := exists_subset_card_eq (s := U) (n := 108*m+1) (by omega)
      exact ⟨W,wu.trans uv,cw,fun _ i iw => h ⟨i,iw.trans wu⟩⟩
    obtain ⟨W,wv,cw⟩ := exists_subset_card_eq space
    exact ⟨W,wv,cw,fun h => (large h).elim⟩
  obtain ⟨W,wv,cw,check⟩ := sufficient
  have valid (x : α) (xw : x ∈ W) (hit : ∀ i, P.A i ⊆ W → x ∈ P.A i) :
      Valid m P.U P.A (W.erase x) := by
    refine .inl ⟨(erase_subset _ _).trans (wv.trans sdiff_subset), ?_, ?_⟩
    · rw [card_erase_of_mem xw]
      omega
    intro i ie
    exact notMem_erase x W (ie (hit i (ie.trans (erase_subset _ _))))
  refine ⟨W,wv,cw,?_⟩
  by_cases has : ∃ i, P.A i ⊆ W
  · obtain ⟨i,ii⟩ := has
    have low : (Z \ P.U).card ≤ 1 := le_of_not_gt (fun h => check h i ii)
    refine ⟨P.A i,ii,by rw [P.half]; omega,?_⟩
    intro x xi
    refine valid x (ii xi) ?_
    intro j jj
    have ij := P.unique_special (by omega) ii jj
    exact ij ▸ xi
  exact ⟨W,Subset.refl _,by omega,fun x xw => valid x xw (fun i iw => (has ⟨i,iw⟩).elim)⟩

theorem deletion_disjoint (wu : W ⊆ P.U) (cw : W.card = 108*m+1)
    (lw : L ⊆ W) :
    (L : Set α).PairwiseDisjoint (fun x => P.petal (W.erase x)) := by
  intro i hi j hj ne
  let R := (W.erase i).erase j
  have iw := lw hi
  have jw := lw hj
  have ji := mem_erase.mpr ⟨ne.symm,jw⟩
  have ru : R ⊆ P.U := (erase_subset _ _).trans ((erase_subset _ _).trans wu)
  have size : R.card + 1 = 108*m := by
    unfold R
    rw [card_erase_of_mem ji,card_erase_of_mem iw]
    have := P.pos
    omega
  have a : j ∈ P.U \ R := mem_sdiff.mpr ⟨wu jw,notMem_erase _ _⟩
  have b : i ∈ P.U \ R := mem_sdiff.mpr ⟨wu iw,fun g => notMem_erase i W (mem_of_mem_erase g)⟩
  have h := P.swap R ru size j a i b ne.symm
  have e : insert j R = W.erase i := insert_erase ji
  have f : insert i R = W.erase j := by
    unfold R
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨ne,iw⟩)]
  rw [e,f] at h
  exact h

#print axioms deletion_pool
#print axioms deletion_disjoint
end Escape.Palette
