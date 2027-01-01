import ReviewAnchoredLoss

/- For a strict veto the count improves enough for every support of size at most 208m.
Independent review by OpenAI Codex revision_ternas, R9.
Research directed by Fernando Moreno Ruiz. -/
namespace Escape.Palette
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ} (P : Palette α m)
variable {V R W L Z Y : Finset α}

theorem strict_pool {M : Finset α} (mark : M ⊆ P.U \ Z) (cm : M.card ≤ 13) (cost : Z.card < 92*m) (space : 108*m+1 ≤ (P.U \ Z).card) :
    ∃ W ⊆ P.U \ Z, W.card = 108*m+1 ∧ M ⊆ W ∧ ∃ L ⊆ W,
      16*m+1+(Z \ P.U).card ≤ L.card ∧ 208*m < (P.U \ Z).card+(L.card-(Z \ P.U).card) ∧
      ∀ i ∈ L, Valid m P.U P.A (W.erase i) := by
  have pos := P.pos
  have zi := card_sdiff_add_card_inter Z P.U
  rw [inter_comm Z P.U] at zi
  have zu := card_sdiff_add_card_inter P.U Z
  rw [P.size] at zu
  have sufficient : ∃ W ⊆ P.U \ Z, W.card = 108*m+1 ∧ M ⊆ W ∧
      (1 < (Z \ P.U).card → ∀ i, ¬ P.A i ⊆ W) := by
    by_cases large : 1 < (Z \ P.U).card
    · obtain ⟨U,mu,uv,cu⟩ := exists_subsuperset_card_eq (n := 108*m+2) mark (by omega) (by omega)
      by_cases h : ∃ i, P.A i ⊆ U
      · obtain ⟨i,ii⟩ := h
        have aux := card_sdiff_add_card_inter (P.A i) M
        have := card_le_card (show P.A i ∩ M ⊆ M from inter_subset_right)
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P.A i \ M).card by rw [P.half] at aux; omega)
        obtain ⟨xi,xm⟩ := mem_sdiff.mp hx
        refine ⟨U.erase x, (erase_subset _ _).trans uv, ?_, ?_, ?_⟩
        · rw [card_erase_of_mem (ii xi)]
          omega
        · intro y ym
          exact mem_erase.mpr ⟨fun h => xm (h ▸ ym),mu ym⟩
        intro _ j jj
        have ij := P.unique_special cu.le ii (jj.trans (erase_subset _ _))
        subst j
        exact notMem_erase x U (jj xi)
      obtain ⟨W,mw,wu,cw⟩ := exists_subsuperset_card_eq (n := 108*m+1) mu (by omega) (by omega)
      exact ⟨W,wu.trans uv,cw,mw,fun _ i iw => h ⟨i,iw.trans wu⟩⟩
    obtain ⟨W,mw,wv,cw⟩ := exists_subsuperset_card_eq mark (by omega) space
    exact ⟨W,wv,cw,mw,fun h => (large h).elim⟩
  obtain ⟨W,wv,cw,mw,check⟩ := sufficient
  have valid (x : α) (xw : x ∈ W) (hit : ∀ i, P.A i ⊆ W → x ∈ P.A i) :
      Valid m P.U P.A (W.erase x) := by
    refine .inl ⟨(erase_subset _ _).trans (wv.trans sdiff_subset), ?_, ?_⟩
    · rw [card_erase_of_mem xw]
      omega
    intro i ie
    exact notMem_erase x W (ie (hit i (ie.trans (erase_subset _ _))))
  refine ⟨W,wv,cw,mw,?_⟩
  by_cases has : ∃ i, P.A i ⊆ W
  · obtain ⟨i,ii⟩ := has
    have low : (Z \ P.U).card ≤ 1 := le_of_not_gt (fun h => check h i ii)
    refine ⟨P.A i,ii,by rw [P.half]; omega,by rw [P.half]; omega,?_⟩
    intro x xi
    refine valid x (ii xi) ?_
    intro j jj
    have ij := P.unique_special (by omega) ii jj
    exact ij ▸ xi
  exact ⟨W,Subset.refl _,by omega,by omega,fun x xw => valid x xw (fun i iw => (has ⟨i,iw⟩).elim)⟩

#print axioms strict_pool
end Escape.Palette

