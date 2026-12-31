import ProjectionShatter

/-!
Prescribed-intersection criterion of López Sanz and OpenAI Codex,
Projected traces and prescribed intersections, Section 2.
The proof counts incidences of finite sets rather than random flags.
-/
open Finset
namespace ExteriorReview
open Density
variable {α : Type*} [DecidableEq α]

theorem prescribedPair : ProjectInput α := by
  intro H S l t i h res room criterion
  let r := S.card - l - t
  change Criterion S.card l r i at criterion
  obtain ⟨il,size,b,M,D,rb,_,n,nd,dm,ratio⟩ := criterion
  have pick : ∀ U ∈ S.powersetCard (l+r), ∃ X ∈ H, X ⊆ U := by
    intro U hu
    obtain ⟨us,ku⟩ := mem_powersetCard.mp hu
    have cap : (S \ U).card ≤ t := by
      rw [card_sdiff_of_subset us,ku]
      unfold r
      omega
    obtain ⟨X,hx,miss⟩ := res (S \ U) (by omega)
    refine ⟨X,hx,?_⟩
    intro x xx
    by_contra no
    exact disjoint_left.mp miss xx (mem_sdiff.mpr ⟨(h X hx).1 xx,no⟩)
  obtain ⟨T,I,Q,A,G,bt,ic,qc,all,good,mass⟩ :=
    phases h pick size rb (i:=i) (by omega) (by omega) ratio
  have gn : G.Nonempty := by
    apply card_pos.mp
    by_contra! no
    rw [show G.card = 0 by omega, Nat.mul_zero] at mass
    omega
  obtain ⟨U,hu⟩ := gn
  have o := (all U).mp (good U hu).1
  let L := S \ ((T ∪ I) ∪ Q)
  have lm : L.card = M := size_of o bt ic qc il.le n
  have ba := extensions o bt ic lm nd all
  obtain ⟨B,gb,wit⟩ := witnesses all good (L:=L) rfl
  have wide : (∑ j ∈ range r, L.card.choose j) < B.card := by
    rw [lm]
    by_contra! no
    have low := Nat.mul_le_mul (gb.trans no) ba
    rw [Nat.mul_comm G.card] at low
    exact (not_le_of_gt mass) low
  obtain ⟨R,rl,rc,shat⟩ := shattered (fun J hj => (wit J hj).1) wide
  obtain ⟨_,tis,qs,d⟩ := structure_of o
  have is : I ⊆ S := subset_union_right.trans tis
  have iq : Disjoint I Q := Disjoint.mono_left subset_union_right d
  have sep : Disjoint (I ∪ Q) L := by
    refine disjoint_left.mpr ?_
    intro x h1 h2
    exact (mem_sdiff.mp h2).2 ((union_subset
      (subset_union_right.trans subset_union_left) subset_union_right) h1)
  exact complete h pick ic qc il.le is qs iq rl rc sdiff_subset sep shat wit

#print axioms prescribedPair
end ExteriorReview
