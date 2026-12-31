import Pressure
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The changed covering queries of the high branch. -/
namespace FractionalDual.Query
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {A B C D E F U V : Finset α} {x y : α}

def cross (A C B D : Finset α) := (A ∪ C) ∩ (B ∪ D)
def rich (A C B D : Finset α) := cross A C B D ∩ ((A ∩ C) ∪ (B ∩ D))
def side (A B D : Finset α) := A ∩ (B ∪ D)
def charge (A C B D : Finset α) :=
  (A ∩ B).card + (A ∩ D).card + (C ∩ B).card + (C ∩ D).card

theorem charges (A C B D : Finset α) :
    (side A B D).card + (side C B D).card ≤ charge A C B D ∧
    (cross A C B D).card + (rich A C B D).card ≤ charge A C B D := by
  have eq : ∀ Z : Finset α, (side Z B D).card + (Z ∩ (B ∩ D)).card =
      (Z ∩ B).card + (Z ∩ D).card := by
    intro Z
    have e : side Z B D = (Z ∩ B) ∪ (Z ∩ D) := by
      ext i
      simp only [side,mem_inter,mem_union]
      grind
    have f : Z ∩ (B ∩ D) = (Z ∩ B) ∩ (Z ∩ D) := by
      ext i
      simp only [mem_inter]
      grind
    rw [e,f,card_union_add_card_inter]
  have sub : rich A C B D ⊆
      (side A B D ∩ side C B D) ∪ (A ∩ (B ∩ D)) ∪ (C ∩ (B ∩ D)) := by
    intro i hi
    simp only [rich,cross,side,mem_inter,mem_union] at *
    grind
  have ub := (card_le_card sub).trans (tresCard ..)
  have both : cross A C B D = side A B D ∪ side C B D := by
    ext i
    simp only [cross,side,mem_inter,mem_union]
    grind
  have h := card_union_add_card_inter (side A B D) (side C B D)
  rw [← both] at h
  have a := eq A
  have c := eq C
  unfold charge
  omega

def sixSet (A C B D E F : Finset α) :=
  rich A C B D ∪ ((B ∩ D) ∩ E) ∪ ((A ∩ C) ∩ F) ∪ (E ∩ F)
def omitC1 (A B D E F U : Finset α) :=
  side A B D ∪ ((B ∩ D) ∩ E) ∪ (A ∩ F) ∪ U
def omitC2 (A B D E F V : Finset α) :=
  side A B D ∪ ((B ∩ D) ∩ F) ∪ (A ∩ E) ∪ V
def omitA1 (C B D E F U : Finset α) :=
  side C B D ∪ ((B ∩ D) ∩ E) ∪ (C ∩ F) ∪ U
def omitA2 (C B D E V : Finset α) :=
  side C B D ∪ ((B ∩ D) \ E) ∪ (C ∩ E) ∪ V

structure Free (A C B D E F : Finset α) : Prop where
  EX : Disjoint E (A ∩ C)
  EM : Disjoint E (cross A C B D)
  FK : Disjoint F ((B ∩ D) ∩ E)
  FM : Disjoint F (cross A C B D)
  FA : Disjoint F (A ∩ E)

theorem Free.localFacts (L : Free A C B D E F) (z : α) :
    (z ∈ E → ¬(z ∈ A ∧ z ∈ C)) ∧
    (z ∈ E → ¬((z ∈ A ∨ z ∈ C) ∧ (z ∈ B ∨ z ∈ D))) ∧
    (z ∈ F → ¬((z ∈ B ∧ z ∈ D) ∧ z ∈ E)) ∧
    (z ∈ F → ¬((z ∈ A ∨ z ∈ C) ∧ (z ∈ B ∨ z ∈ D))) ∧
    (z ∈ F → ¬(z ∈ A ∧ z ∈ E)) := by
  have e : z ∈ E → z ∉ (A ∩ C) := fun h => disjoint_left.mp L.EX h
  have m : z ∈ E → z ∉ cross A C B D := fun h => disjoint_left.mp L.EM h
  have f : z ∈ F → z ∉ ((B ∩ D) ∩ E) := fun h => disjoint_left.mp L.FK h
  have n : z ∈ F → z ∉ cross A C B D := fun h => disjoint_left.mp L.FM h
  have a : z ∈ F → z ∉ (A ∩ E) := fun h => disjoint_left.mp L.FA h
  simp only [cross,mem_inter,mem_union] at e m f n a
  exact ⟨e,m,f,n,a⟩

theorem Free.six (L : Free A C B D E F)
    (a : x ∈ A ∨ y ∈ A) (c : x ∈ C ∨ y ∈ C)
    (b : x ∈ B ∨ y ∈ B) (d : x ∈ D ∨ y ∈ D) (e : x ∈ E ∨ y ∈ E) (f : x ∈ F ∨ y ∈ F) :
    x ∈ sixSet A C B D E F ∧ y ∈ sixSet A C B D E F := by
  have hx := L.localFacts x
  have hy := L.localFacts y
  simp only [sixSet,rich,cross,mem_inter,mem_union]
  grind

theorem Free.omitC (L : Free A C B D E F) (split : E ∩ F ⊆ U ∪ V)
    (a : x ∈ A ∨ y ∈ A)
    (b : x ∈ B ∨ y ∈ B) (d : x ∈ D ∨ y ∈ D) (e : x ∈ E ∨ y ∈ E) (f : x ∈ F ∨ y ∈ F) :
    (x ∈ omitC1 A B D E F U ∧ y ∈ omitC1 A B D E F U) ∨
    (x ∈ omitC2 A B D E F V ∧ y ∈ omitC2 A B D E F V) := by
  have hx := L.localFacts x
  have hy := L.localFacts y
  have sx : x ∈ E ∩ F → x ∈ U ∪ V := fun h => split h
  have sy : y ∈ E ∩ F → y ∈ U ∪ V := fun h => split h
  simp only [omitC1,omitC2,side,mem_inter,mem_union] at sx sy ⊢
  grind

theorem Free.omitA (L : Free A C B D E F) (split : (E ∩ F) \ C ⊆ U ∪ V)
    (c : x ∈ C ∨ y ∈ C)
    (b : x ∈ B ∨ y ∈ B) (d : x ∈ D ∨ y ∈ D) (e : x ∈ E ∨ y ∈ E) (f : x ∈ F ∨ y ∈ F) :
    (x ∈ omitA1 C B D E F U ∧ y ∈ omitA1 C B D E F U) ∨
    (x ∈ omitA2 C B D E V ∧ y ∈ omitA2 C B D E V) := by
  have hx := L.localFacts x
  have hy := L.localFacts y
  have sx : x ∈ (E ∩ F) \ C → x ∈ U ∪ V := fun h => split h
  have sy : y ∈ (E ∩ F) \ C → y ∈ U ∪ V := fun h => split h
  simp only [omitA1,omitA2,side,mem_inter,mem_union,mem_sdiff] at sx sy ⊢
  grind

#print axioms charges
#print axioms Free.six
#print axioms Free.omitC
#print axioms Free.omitA
end FractionalDual.Query
