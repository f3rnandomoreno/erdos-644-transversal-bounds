import ProjectionFibres

/-!
Select a shattered r-set and complete the intersection using a fresh
witness on I, Q and this set. We use the finite-set version of the
Sauer–Shelah inequality from Mathlib, with an explicit finite support L.
-/
open Finset
namespace ExteriorReview.Density
variable {α : Type*} [DecidableEq α] {l r b i M D : ℕ}
variable {S T I Q U L R : Finset α} {H : Set (Finset α)}
variable {B : Finset (Finset α)}

theorem shattered (onL : ∀ X ∈ B, X ⊆ L)
    (wide : (∑ j ∈ range r, L.card.choose j) < B.card) :
    ∃ R ⊆ L, R.card = r ∧ B.Shatters R := by
  by_contra no
  have sub : B.shatterer ⊆ (range r).biUnion (fun j => L.powersetCard j) := by
    intro W hw
    have ws := mem_shatterer.mp hw
    obtain ⟨X,hx,wx⟩ := ws.exists_superset
    have wl := wx.trans (onL X hx)
    have small : W.card < r := by
      by_contra! h
      obtain ⟨R,rw,rc⟩ := exists_subset_card_eq h
      exact no ⟨R,rw.trans wl,rc,ws.mono_right rw⟩
    exact mem_biUnion.mpr ⟨W.card,mem_range.mpr small, mem_powersetCard.mpr ⟨wl,rfl⟩⟩
  have z := (B.card_le_card_shatterer.trans (card_le_card sub)).trans card_biUnion_le
  simp_rw [card_powersetCard] at z
  exact (not_le_of_gt wide) z

theorem complete (h : ∀ X ∈ H, X ⊆ S ∧ X.card = l)
    (pick : ∀ U ∈ S.powersetCard (l+r), ∃ X ∈ H, X ⊆ U)
    (ic : I.card = i) (qc : Q.card = l-i) (hi : i ≤ l)
    (is : I ⊆ S) (qs : Q ⊆ S) (iq : Disjoint I Q)
    (rl : R ⊆ L) (rc : R.card = r) (ls : L ⊆ S)
    (sep : Disjoint (I ∪ Q) L)
    (shat : B.Shatters R)
    (wit : ∀ J ∈ B, J ⊆ L ∧ ∃ X ∈ H, I ⊆ X ∧ Disjoint Q X ∧ L ∩ X = J) :
    ∃ X ∈ H, ∃ Y ∈ H, (X ∩ Y).card = i := by
  have dis := Disjoint.mono_right rl sep
  have full : (I ∪ Q ∪ R).card = l+r := by
    rw [card_union_of_disjoint dis,card_union_of_disjoint iq,ic,qc,rc]
    omega
  obtain ⟨Y,hy,sub⟩ := pick _ (mem_powersetCard.mpr
    ⟨union_subset (union_subset is qs) (rl.trans ls),full⟩)
  have pay : i-(I ∩ Y).card ≤ (R ∩ Y).card := by
    have cover : Y ⊆ (I ∩ Y) ∪ Q ∪ (R ∩ Y) := by
      intro x hx
      have z := sub hx
      simp only [mem_inter,mem_union] at z ⊢
      grind
    have cost := (card_le_card cover).trans (Cobertura.tresCard _ _ _)
    rw [(h Y hy).2,qc] at cost
    omega
  obtain ⟨Z,zr,sz⟩ := exists_subset_card_eq pay
  obtain ⟨J,hj,ej⟩ := shat (zr.trans inter_subset_left)
  obtain ⟨_,X,hx,ix,qx,trace⟩ := wit J hj
  have tr : R ∩ X = Z := by
    rw [← ej, ← trace, ← inter_assoc,inter_eq_left.mpr rl]
  have join : X ∩ Y = (I ∩ Y) ∪ Z := by
    ext x
    have y := @sub x
    have a := @ix x
    have b := @disjoint_left.mp qx x
    have c := @zr x
    have d := Finset.ext_iff.mp tr x
    simp only [mem_inter,mem_union] at y c d ⊢
    grind
  have dd : Disjoint (I ∩ Y) Z :=
    Disjoint.mono (inter_subset_left.trans subset_union_left) (zr.trans inter_subset_left) dis
  have le : (I ∩ Y).card ≤ i := ic ▸ card_le_card inter_subset_left
  refine ⟨X,hx,Y,hy,?_⟩
  rw [join,card_union_of_disjoint dd,sz]
  omega

#print axioms shattered
#print axioms complete
end ExteriorReview.Density
