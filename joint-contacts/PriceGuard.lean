import PriceBalanced

/-!
Guard the double points of the two generating triples. An exterior
point of Z used on the first generator is unavailable to the second,
so the same point should be charged only once.
Research directed by Fernando Moreno Ruiz.
-/
namespace ContactPrice
open Finset Cobertura Seis Amplitud TripleCharge Positive
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z : Finset α} {k T a b t d m e z r : ℕ} {R : Lista α}

variable {X Y : Finset α}

def guard (A I Z : Finset α) := I ∪ (A ∩ Z)
def extra (A B Z : Finset α) := (B ∩ Z) \ A
def bill (A B Z X : Finset α) := (B ∩ X) \ (A ∪ Z)

def Safe (H : Set (Finset α)) (A I Z B C : Finset α) :=
  admissiblePair H A (guard A I Z) B C ∧ Disjoint (B ∩ C) Z

theorem Safe.basic (s : Safe H A I Z B C) : admissiblePair H A I B C :=
  ⟨s.1.1,s.1.2.1,s.1.2.2.1.mono_right subset_union_left,
    s.1.2.2.2.1.mono_right subset_union_left,s.1.2.2.2.2⟩

theorem safeCap (s : Safe H A I Z B C) :
    (guard A I Z).card+(extra A B Z).card+(extra A C Z).card ≤ I.card+Z.card := by
  have g := card_union_le I (A ∩ Z)
  have no : Disjoint (extra A B Z) (extra A C Z) := by
    refine disjoint_left.mpr fun x xb xc => ?_
    obtain ⟨xB,xZ⟩ := mem_inter.mp (mem_sdiff.mp xb).1
    have xC := (mem_inter.mp (mem_sdiff.mp xc).1).1
    exact disjoint_left.mp s.2 (mem_inter.mpr ⟨xB,xC⟩) xZ
  have inc : extra A B Z ∪ extra A C Z ⊆ Z \ A := by
    intro x hx
    simp only [extra,mem_union,mem_inter,mem_sdiff] at hx ⊢
    tauto
  have le := card_le_card inc
  rw [card_union_of_disjoint no] at le
  have eq := card_sdiff_add_card_inter Z A
  rw [inter_comm Z A] at eq
  unfold guard
  omega

theorem singleCap (A B I Z : Finset α) :
    (guard A I Z).card+(extra A B Z).card ≤ I.card+Z.card := by
  have g := card_union_le I (A ∩ Z)
  have inc : extra A B Z ⊆ Z \ A := by
    intro x hx
    simp only [extra,mem_inter,mem_sdiff] at hx ⊢
    tauto
  have le := card_le_card inc
  have eq := card_sdiff_add_card_inter Z A
  rw [inter_comm Z A] at eq
  unfold guard
  omega

theorem billSum (A B X Z : Finset α) :
    (extra A B (Z ∪ X)).card = (extra A B Z).card + (bill A B Z X).card := by
  have eq : extra A B (Z ∪ X) = extra A B Z ∪ bill A B Z X := by
    ext x
    simp only [extra,bill,mem_union,mem_inter,mem_sdiff]
    tauto
  rw [eq,card_union_of_disjoint]
  refine disjoint_left.mpr fun x hx hy => ?_
  simp only [extra,bill,mem_union,mem_inter,mem_sdiff] at hx hy
  tauto

#print axioms Safe.basic
#print axioms safeCap
#print axioms singleCap
#print axioms billSum
end ContactPrice
