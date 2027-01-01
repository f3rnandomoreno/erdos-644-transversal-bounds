import PricePair

/-!
The second generator pays only for the part of its veto still
present in the first generator and outside the reference row.
Research directed by Fernando Moreno Ruiz.
-/
namespace ContactPrice
open Finset Cobertura Seis Amplitud TripleCharge Positive
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z : Finset α} {k T a b t d m e z r : ℕ} {R : Lista α}

theorem first (hr : Resiste H (T+1)) (ia : I ⊆ A) (cap : I.card ≤ T) :
    ∃ B ∈ H, Disjoint B I ∧ (A ∩ B).card ≤ A.card-T := by
  obtain ⟨B,hb,size,miss⟩ := prioridad hr ia
  exact ⟨B,hb,(disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))).symm,size⟩

theorem companion (hr : Resiste H (T+1)) (hb : B ∈ H) (ia : I ⊆ A)
    (bi : Disjoint B I) (cap : I.card+(A ∩ B).card+((B ∩ Z) \ A).card ≤ T) :
    ∃ C, admissiblePair H A I B C ∧ Disjoint (B ∩ C) Z ∧
         (A ∩ C).card ≤ A.card-T+((B ∩ Z) \ A).card := by
  let L := (B ∩ Z) \ A
  have sub := union_subset (show I ∪ (A ∩ B) ⊆ A ∪ L from
    (union_subset ia inter_subset_left).trans subset_union_left)
    (show L ⊆ A ∪ L from subset_union_right)
  obtain ⟨C,hc,size,miss⟩ := prioridad hr sub
  have v := tresCard I (A ∩ B) L
  change I.card + (A ∩ B).card + L.card ≤ T at cap
  have no : Disjoint C (I ∪ (A ∩ B) ∪ L) :=
    (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))).symm
  obtain ⟨u,cl⟩ := disjoint_union_right.mp no
  obtain ⟨ci,cab⟩ := disjoint_union_right.mp u
  have bc : Disjoint (B ∩ C) A := by
    refine disjoint_left.mpr fun x hx xa => ?_
    obtain ⟨xb,xc⟩ := mem_inter.mp hx
    exact disjoint_left.mp cab xc (mem_inter.mpr ⟨xa,xb⟩)
  refine ⟨C,⟨hb,hc,bi,ci,bc⟩,?_,?_⟩
  · refine disjoint_left.mpr fun x hx xz => ?_
    obtain ⟨xb,xc⟩ := mem_inter.mp hx
    exact disjoint_left.mp cl xc (mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨xb,xz⟩,disjoint_left.mp bc hx⟩)
  have le := card_le_card (inter_subset_inter (subset_union_left : A ⊆ A ∪ L) (Subset.refl C))
  have := card_union_le A L
  change (A ∩ C).card ≤ A.card-T+L.card
  omega

#print axioms first
#print axioms companion
end ContactPrice
