import MassMultiplicity

/-!
Arbitrary finite intersections. Losses are counted by the number of
failed tests at each point, so no independence assumption is needed.
Research directed by Fernando Moreno Ruiz.
-/
namespace ManyContacts
open Finset Cobertura Seis Amplitud TripleCharge Positive ContactPrice ContactWeights CoverWeights Presion
variable {α β : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z L X Y : Finset α} {k T a b t d m e z r c : ℕ} {R S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ} {ι : Finset β} {L' D' : β → Finset α}

def common (ι : Finset β) (L : β → Finset α) (U : Finset α) : Finset α :=
  U.filter fun x => ∀ i ∈ ι, x ∈ L i

theorem memCommon {x : α} : x ∈ common ι L' U ↔ x ∈ U ∧ ∀ i ∈ ι, x ∈ L' i :=
  mem_filter

theorem commonSub : common ι L' U ⊆ U := filter_subset _ _

theorem damaged (ι : Finset β) (L : β → Finset α) (nn : ∀ x ∈ U, 0 ≤ ω x) :
    (∑ x ∈ U, ω x) ≤ (∑ x ∈ common ι L U, ω x) +
      (∑ i ∈ ι, ∑ x ∈ U \ L i, ω x) := by
  let D := fun i => U \ L i
  have eq (i : β) : D i ∩ U = U \ L i := inter_eq_left.mpr sdiff_subset
  have s := swap ι D U ω
  simp_rw [eq] at s
  rw [s]
  unfold common
  rw [sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  split
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (nn _ hx))
  next h =>
    push Not at h
    obtain ⟨i,hi,miss⟩ := h
    have pos : 0 < loadAt ι D x := card_pos.mpr
      ⟨i,mem_filter.mpr ⟨hi,mem_sdiff.mpr ⟨hx,miss⟩⟩⟩
    have ge : (1 : ℚ) ≤ loadAt ι D x := by exact_mod_cast pos
    rw [zero_add]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ge (nn x hx)

theorem clear (top : Top k V Z ω μ) {x y e : ℚ} (nn : 0 ≤ e)
    (bound : μ*x ≤ μ*y + e) : x ≤ y+k*e := by
  rcases le_total x y with a|a
  · exact a.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) nn))
  linarith only [mul_le_mul_of_nonneg_right top.big (sub_nonneg.mpr a),
    mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℚ) k)]

#print axioms damaged
#print axioms clear
end ManyContacts
