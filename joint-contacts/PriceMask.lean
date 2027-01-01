import PriceSupply

/-!
Test all masks after both pairs of generators have been selected.
A test is made against the entire first contact family.
Research directed by Fernando Moreno Ruiz.
-/
namespace ContactPrice
open Finset Cobertura Seis Amplitud TripleCharge Positive
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z : Finset α} {k T a b t d m e z r : ℕ} {R : Lista α}

variable {X Y : Finset α}

def Test (H : Set (Finset α)) (A I Z U : Finset α) (r : ℕ) :=
  ∀ P ∈ Family H A I Z, r ≤ (P ∩ U).card

theorem Test.individual (mask : Test H A I Z U r) (pos : 0 < r)
    (hr : Resiste H (T+1)) (row : Row H A I Z B T a) :
    r+a ≤ (B ∩ U).card := by
  obtain ⟨C,c,bound,_⟩ := prioridad (alternatives hr row) (Subset.refl (B ∩ U))
  have p := mask (B ∩ C) ⟨B,C,c,rfl⟩
  have eq : B ∩ C ∩ U = B ∩ U ∩ C := by
    ext x
    simp only [mem_inter]
    tauto
  rw [eq] at p
  omega

theorem Test.paired (mask : Test H A I Z U r) (pos : 0 < r)
    (hr : Resiste H (T+1)) (one : Row H A I Z B T a) (two : Row H A I Z C T t) :
    2*r+a+t ≤ (B ∩ C ∩ U).card+U.card := by
  have x := mask.individual pos hr one
  have y := mask.individual pos hr two
  have eq := card_union_add_card_inter (B ∩ U) (C ∩ U)
  have pay := card_le_card (union_subset (inter_subset_right : B ∩ U ⊆ U)
    (inter_subset_right : C ∩ U ⊆ U))
  have same : B ∩ U ∩ (C ∩ U) = B ∩ C ∩ U := by
    ext x
    simp only [mem_inter]
    tauto
  rw [same] at eq
  omega

def Priority (P V Y : Finset α) (b : ℕ) :=
  Disjoint V Y ∧ ((P ∪ Y) ∩ V).card ≤ (P ∪ Y).card-b

theorem priority (rev : Resiste (Family H A J Z) (b+1)) (P : Finset α)
    (small : Y.card ≤ b) :
    ∃ D E, Safe H A J Z D E ∧ Priority P (D ∩ E) Y b := by
  obtain ⟨_,⟨D,E,opp,rfl⟩,pay,miss⟩ := prioridad rev (subset_union_right : Y ⊆ P ∪ Y)
  exact ⟨D,E,opp,(disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (show (Y ∩ (D ∩ E)).card=0 by omega))).symm,pay⟩

theorem Priority.small (pr : Priority P V Y b) (sub : U ⊆ V) (pos : 0 < (P ∩ U).card) :
    (P ∩ U).card+b ≤ P.card+(Y \ P).card := by
  have cap := card_le_card (show P ∩ U ⊆ (P ∪ Y) ∩ V from
    inter_subset_inter subset_union_left sub)
  have pay := pr.2
  have eq := card_union_add_card_inter P Y
  have cut := card_sdiff_add_card_inter Y P
  rw [inter_comm Y P] at cut
  omega

theorem Test.total (mask : Test H A I Z U r) (pos : 0 < r)
    (hr : Resiste H (T+1)) (one : Row H A I Z B T a) (two : Row H A I Z C T t)
    (sf : Safe H A I Z B C) (pr : Priority (B ∩ C) V Y b) (sub : U ⊆ V) :
    2*r+a+t+b ≤ (B ∩ C).card+U.card+(Y \ (B ∩ C)).card := by
  have price := mask.paired pos hr one two
  have hit := mask (B ∩ C) ⟨B,C,sf,rfl⟩
  have cap := pr.small sub (by omega)
  omega

#print axioms Test.individual
#print axioms Test.paired
#print axioms priority
#print axioms Priority.small
#print axioms Test.total
end ContactPrice
