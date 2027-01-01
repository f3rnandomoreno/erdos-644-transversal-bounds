import PriceFixed

/-!
For any two fixed generators the separate prices hold simultaneously
on every opposite contact. A veto on their common part converts this
to a lower bound on the sum of two contact sizes.
Research directed by Fernando Moreno Ruiz.
-/
namespace ContactPrice
open Finset Cobertura Seis Amplitud TripleCharge Positive
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z : Finset α} {k T a b t d m e z r : ℕ} {R : Lista α}

theorem twoRows (hr : Resiste H (T+1)) (mn : Minima H R) (pos : 0 < (quad R).card)
    (ha : A ∈ H) (part : A ⊆ I ∪ J) (pair : admissiblePair H A I B C)
    (roomB : I.card+(A ∩ B).card+r ≤ T) (roomC : I.card+(A ∩ C).card+t ≤ T)
    (v : V ∈ contacts H A J) :
    2*(quad R).card+r+t ≤ (B ∩ C ∩ V).card+V.card := by
  have x := rowPrice hr mn pos ha part pair.1 pair.2.2.1 roomB v
  have y := displaced hr mn pos ha part pair roomC v
  have eq := card_union_add_card_inter (B ∩ V) (C ∩ V)
  have pay := card_le_card (union_subset (inter_subset_right : B ∩ V ⊆ V)
    (inter_subset_right : C ∩ V ⊆ V))
  have same : B ∩ V ∩ (C ∩ V) = B ∩ C ∩ V := by
    ext x
    simp only [mem_inter]
    tauto
  rw [same] at eq
  omega

theorem combined (hr : Resiste H (T+1)) (mn : Minima H R) (pos : 0 < (quad R).card)
    (ha : A ∈ H) (part : A ⊆ I ∪ J) (pair : admissiblePair H A I B C)
    (roomB : I.card+(A ∩ B).card+r ≤ T) (roomC : I.card+(A ∩ C).card+t ≤ T)
    (rev : Resiste (contacts H A J) (b+1)) (small : Z.card ≤ b) :
    ∃ V ∈ contacts H A J, Disjoint V Z ∧
      2*(quad R).card+r+t ≤ (B ∩ C ∩ V).card+V.card ∧
      2*(quad R).card+r+t+b ≤ ((B ∩ C) ∪ Z).card+V.card := by
  obtain ⟨V,v,pay,miss⟩ := prioridad rev (subset_union_right : Z ⊆ (B ∩ C) ∪ Z)
  have no := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (show (Z ∩ V).card=0 by omega))
  have price := twoRows hr mn pos ha part pair roomB roomC v
  have large := contactsCross mn ha part
    (show B ∩ C ∈ contacts H A I from ⟨B,C,pair,rfl⟩) v
  have le := card_le_card (show B ∩ C ∩ V ⊆ (B ∩ C ∪ Z) ∩ V from
    inter_subset_inter subset_union_left (Subset.refl _))
  exact ⟨V,v,no.symm,price,by omega⟩

#print axioms twoRows
#print axioms combined
end ContactPrice
