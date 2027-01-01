import ReviewSharp
import EscapeSeparation

/- The original support displays exact resistance at full exterior
length, followed by a drop to at most six. No P7 assumption.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Palette
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ} (P : Palette α m)
variable {V R W L Z Y : Finset α}

theorem exact_separation :
    ∃ F ∈ P.H, ∃ Y : Finset α, F ⊆ Y ∧ Y.card = 212*m ∧
      Resiste (P.Broad Y (12*m-1)) (92*m) ∧
      (∃ Z : Finset α, Z.card = 92*m ∧ Z ⊆ P.U ∧
        ∀ G ∈ P.Broad Y (12*m-1), ¬Disjoint G Z) ∧
      (∀ Z : Finset α, Z.card ≤ 92*m →
        (∀ G ∈ P.Broad Y (12*m-1), ¬Disjoint G Z) → Z ⊆ P.U) ∧
      (∃ Q : Finset α, Q.card ≤ 6 ∧ ∀ G ∈ P.Broad Y (12*m), ¬Disjoint G Q) ∧
      ¬Game P.H (Common Y) 0 2 0 ∧ ¬P7 P.H := by
  have pos := P.pos
  have sz := P.size
  obtain ⟨L,E,cl,_,all⟩ := P.fan (Z:=∅) (by simp; omega)
  rw [card_empty] at cl
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<L.card by omega)
  obtain ⟨e,_,w⟩ := all i hi
  let Y := P.U ∪ E i
  have uy : P.U ⊆ Y := subset_union_left
  have ey : E i ⊆ Y := subset_union_right
  have ny : Y.card=212*m := by
    have := card_sdiff_add_card (E i) P.U
    rw [union_comm (E i)] at this
    unfold Y
    omega
  have out : (Y \ P.U).card ≤ 16*m := by
    have := card_sdiff_of_subset uy
    omega
  obtain ⟨a,b,c⟩ := P.sharp_full out
  have small := c ⟨E i,e,by rw [sdiff_eq_empty_iff_subset.mpr ey,card_empty]; omega⟩
  have sparse := P.cheap uy
  obtain ⟨_,_,_,_,_,_,_,no⟩ := P.separation
  refine ⟨E i,e,Y,ey,ny,a,small,fun Z z h => (b Z z h).2,?_,
    noGame (by simp : (∅ : Finset α).card ≤ 0) sparse,no⟩
  have points (j : Idx) : ∃ x, x ∈ P.A j := by
    exact card_pos.mp (by rw [P.half]; omega)
  choose x hx using points
  refine ⟨univ.image x,card_image_le.trans (card_fin 6).le,?_⟩
  rintro _ ⟨⟨B,h,rfl⟩,wide⟩
  rcases h with ord|⟨j,rfl⟩
  · have total := P.total B (.inl ord)
    have sub : (B ∪ P.petal B) \ Y ⊆ P.petal B := fun _ h =>
      (mem_union.mp (mem_sdiff.mp h).1).resolve_left (fun f => (mem_sdiff.mp h).2 (uy (ord.1 f)))
    have := ord.2.1
    have := card_le_card sub
    omega
  exact not_disjoint_iff.mpr ⟨x j,mem_union_left _ (hx j),mem_image_of_mem x (mem_univ j)⟩

#print axioms exact_separation
end Escape.Palette
