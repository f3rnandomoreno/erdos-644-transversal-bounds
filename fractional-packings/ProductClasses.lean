import ProductAllocation

/-! Classes of incidences for the product lemma of energy.tex, Section 2. -/
namespace FractionalDual.Query.Product
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B D E F : Finset α} {m : ℕ}

def common (B D E : Finset α) := (B ∩ D) ∩ E
def touch (A B D E : Finset α) := (A ∩ B) ∪ (A ∩ D) ∪ (A ∩ E)
def onlyOne (A B D E : Finset α) := (A ∩ B) \ (D ∪ E)
def twice (A B D E : Finset α) :=
  ((A ∩ B) ∩ (A ∩ D)) ∪ (((A ∩ B) ∪ (A ∩ D)) ∩ (A ∩ E))
def largest (A B D E : Finset α) :=
  max (max (onlyOne A B D E).card (onlyOne A D B E).card) (onlyOne A E B D).card

theorem charges (ak : Disjoint A (common B D E)) :
    (touch A B D E).card + (twice A B D E).card = productCost A B D E ∧
    (twice A B D E).card + (onlyOne A B D E).card + (onlyOne A D B E).card +
      (onlyOne A E B D).card = (touch A B D E).card := by
  constructor
  · have sep : Disjoint ((A ∩ B) ∩ (A ∩ D)) (((A ∩ B) ∪ (A ∩ D)) ∩ (A ∩ E)) := by
      rw [disjoint_left]
      intro x hx hy
      apply disjoint_left.mp ak (mem_inter.mp (mem_inter.mp hx).1).1
      simp only [common, mem_inter, mem_union] at hx hy ⊢
      grind
    have q := card_union_add_card_inter (A ∩ B) (A ∩ D)
    have r := card_union_add_card_inter ((A ∩ B) ∪ (A ∩ D)) (A ∩ E)
    unfold productCost touch twice
    rw [card_union_of_disjoint sep]
    omega
  have partition : twice A B D E ∪ onlyOne A B D E ∪ onlyOne A D B E ∪
      onlyOne A E B D = touch A B D E := by
    ext x
    simp only [touch, twice, onlyOne, mem_union, mem_sdiff, mem_inter]
    grind
  have s1 : Disjoint (twice A B D E) (onlyOne A B D E) := by
    rw [disjoint_left]
    intro x h g
    simp only [twice, onlyOne, mem_union, mem_sdiff, mem_inter] at h g
    grind
  have s2 : Disjoint (twice A B D E ∪ onlyOne A B D E) (onlyOne A D B E) := by
    rw [disjoint_left]
    intro x h g
    simp only [twice, onlyOne, mem_union, mem_sdiff, mem_inter] at h g
    grind
  have s3 : Disjoint (twice A B D E ∪ onlyOne A B D E ∪ onlyOne A D B E)
      (onlyOne A E B D) := by
    rw [disjoint_left]
    intro x h g
    simp only [twice, onlyOne, mem_union, mem_sdiff, mem_inter] at h g
    grind
  rw [← partition, card_union_of_disjoint s3, card_union_of_disjoint s2,
    card_union_of_disjoint s1]

theorem paid (A B D E : Finset α) :
    (onlyOne A B D E).card + (A ∩ E).card ≤ productCost A B D E ∧
    (onlyOne A D B E).card + (A ∩ E).card ≤ productCost A B D E ∧
    (onlyOne A E B D).card ≤ (A ∩ E).card ∧
    largest A B D E ≤ productCost A B D E := by
  have u : (onlyOne A B D E).card ≤ (A ∩ B).card := card_le_card sdiff_subset
  have v : (onlyOne A D B E).card ≤ (A ∩ D).card := card_le_card sdiff_subset
  have w : (onlyOne A E B D).card ≤ (A ∩ E).card := card_le_card sdiff_subset
  unfold productCost largest
  omega

structure Prepared (A B D E F : Finset α) (m : ℕ) : Prop where
  fk : Disjoint F (common B D E)
  fw : Disjoint F (touch A B D E)
  small : (A ∩ F).card ≤ m + (common B D E).card
  rank : F.card ≤ 4*m

/-- Fill the veto with as much of A as is available. This also covers
the case when the rank assumption is an inequality. -/
theorem prepare (hr : Resiste H (3*m+1)) (size : ∀ F ∈ H, F.card ≤ 4*m)
    (a : A ∈ H) (ak : Disjoint A (common B D E))
    (thin : (common B D E).card + productCost A B D E ≤ 2*m) :
    ∃ F ∈ H, Prepared A B D E F m := by
  let W := touch A B D E
  let K := common B D E
  have sub : W ⊆ A := union_subset (union_subset inter_subset_left inter_subset_left)
    inter_subset_left
  have wk : K.card + W.card ≤ 2*m := by
    have := (charges ak).1
    unfold K W
    omega
  have cw := card_sdiff_add_card_eq_card sub
  have ck := card_union_le K W
  obtain ⟨F, f, dis, fill⟩ := reply hr (K ∪ W) (A \ W) (by omega)
  obtain ⟨fk, fw⟩ := disjoint_union_right.mp dis
  have eq : (A \ W) ∩ F = A ∩ F := by
    ext x
    have : x ∈ F → x ∉ W := fun h => disjoint_left.mp fw h
    simp only [mem_sdiff, mem_inter]
    grind
  rw [eq] at fill
  refine ⟨F, f, fk, fw, ?_, size F f⟩
  have := size A a
  change (A ∩ F).card ≤ m + K.card
  omega

#print axioms charges
#print axioms paid
#print axioms prepare
end FractionalDual.Query.Product
