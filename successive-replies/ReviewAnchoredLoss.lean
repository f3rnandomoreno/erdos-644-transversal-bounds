import ReviewModification
import ReviewSeparation

/- The sharp loss occurs on an anchored support of size at most k+T.
The same modified family also has the quite different anchored support
from exact_separation. No assertion identifies these two supports.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Palette
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ} (P : Palette α m)

def AnchoredLoss : Prop :=
  ∃ Y : Finset α, Y.card=208*m+1 ∧ Y.card ≤ 212*m ∧ P.special 0 ⊆ Y ∧
    Resiste (P.Broad Y (12*m-2)) (92*m) ∧
    (∃ Z : Finset α, Z.card=92*m ∧ Z ⊆ P.U ∧ ∀ G ∈ P.Broad Y (12*m-2), ¬Disjoint G Z) ∧
    ¬Resiste (P.Broad Y (12*m-1)) (92*m)

theorem realize_loss (sep : P.Separate) :
    ∃ Q : Palette α m, Q.U=P.U ∧ Q.A=P.A ∧ Q.AnchoredLoss := by
  classical
  have pos := P.pos
  have sz := P.size
  obtain ⟨W,aw,wu,cw⟩ := exists_subsuperset_card_eq (n:=108*m+1) (P.incl 0)
    (by rw [P.half]; omega) (by omega)
  obtain ⟨x,hx,cx,dis⟩ := P.distinguished sep wu cw aw
  obtain ⟨X,sub,c⟩ := exists_subset_card_eq (s:=(P.A 0).image x) (n:=20*m) (by omega)
  obtain ⟨Q,qu,qa,qp⟩ := P.modify sep wu cw aw hx sub (dis.mono_left sub) c
  let Y := W ∪ (P.A 0).image x
  have wy : W ⊆ Y := subset_union_left
  have anchor : Q.special 0 ⊆ Y := by
    unfold special
    rw [qa,qp,revised,ite_eq_left rfl]
    exact union_subset_union aw sub
  have ny : Y.card=208*m+1 := by
    unfold Y
    rw [card_union_of_disjoint (dis.symm.mono_left wu),cx,cw]
    omega
  obtain ⟨lower,_,upper⟩ := Q.single_threshold (Y:=Y) (by omega)
  have cut := upper ⟨_,Q.sixRows 0,by rw [sdiff_eq_empty_iff_subset.mpr anchor,card_empty]; omega⟩
  refine ⟨Q,qu,qa,Y,ny,by omega,anchor,lower,cut,?_⟩
  intro res
  obtain ⟨F,⟨⟨B,h,rfl⟩,wide⟩,avoid⟩ := res (P.U \ W)
    (by rw [card_sdiff_of_subset wu]; omega)
  have bw : B ⊆ W := by
    intro i ib
    by_contra no
    have iu := (Q.basic h).1 ib
    rw [qu] at iu
    exact disjoint_left.mp avoid (mem_union_left _ ib) (mem_sdiff.mpr ⟨iu,no⟩)
  rw [qa,qu] at h
  rcases h with ord|⟨j,rfl⟩
  · have cb := ord.2.1
    have neq : B ≠ P.A 0 := by intro eq; exact ord.2.2 0 eq.symm.subset
    obtain ⟨i,g⟩ := card_pos.mp (show 0 < (W \ B).card by rw [card_sdiff_of_subset bw]; omega)
    obtain ⟨iw,ib⟩ := mem_sdiff.mp g
    have inc : B ⊆ W.erase i := fun j jb => mem_erase.mpr ⟨fun e => ib (e ▸ jb),bw jb⟩
    have eq := eq_of_subset_of_card_le inc (by rw [card_erase_of_mem iw]; omega)
    have ia : i ∈ P.A 0 := by
      by_contra no
      apply ord.2.2 0
      rw [eq]
      intro j hj
      exact mem_erase.mpr ⟨fun e => no (e ▸ hj),aw hj⟩
    have xp : x i ∈ P.petal B := by rw [eq]; exact hx i ia
    have ext : (B ∪ P.petal B) \ Y ⊆ (P.petal B).erase (x i) := by
      intro y hy
      obtain ⟨member,miss⟩ := mem_sdiff.mp hy
      have xY : x i ∈ Y := mem_union_right _ (mem_image_of_mem x ia)
      exact mem_erase.mpr ⟨fun e => miss (e.symm ▸ xY),
        (mem_union.mp member).resolve_left (fun g => miss (wy (bw g)))⟩
    have n := card_le_card ext
    rw [card_erase_of_mem xp] at n
    have := P.total B (.inl ord)
    change 12*m-1 < ((B ∪ Q.petal B) \ Y).card at wide
    rw [qp,revised,ite_eq_right neq] at wide
    omega
  have eq := P.unique_special (by omega) aw bw
  subst j
  rw [special,qa] at anchor
  change 12*m-1 < ((P.A 0 ∪ Q.petal (P.A 0)) \ Y).card at wide
  rw [sdiff_eq_empty_iff_subset.mpr anchor,card_empty] at wide
  omega

theorem anchored_example (pos : 0 < m) :
    ∃ Q : Palette (Design.World m) m, Q.U=Design.core m ∧ Q.A=Design.ref m ∧
      Q.AnchoredLoss ∧ ¬P7 Q.H := by
  have separate : (Design.make pos).Separate :=
    fun _ su _ vu ne => Design.pair su vu ne
  obtain ⟨Q,u,a,h⟩ := (Design.make pos).realize_loss separate
  obtain ⟨_,_,_,_,_,_,_,_,_,n⟩ := Q.exact_separation
  exact ⟨Q,u,a,h,n.2⟩

#print axioms realize_loss
#print axioms anchored_example
end Escape.Palette
