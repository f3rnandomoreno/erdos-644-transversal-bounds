import ProjectionParameters
import Mathlib.Combinatorics.SetFamily.Shatter

/-!
A double-counting proof of the projection step of López Sanz and OpenAI
Codex. This module selects one side of a relation by weighted averaging.
-/
open Finset
namespace ExteriorReview.Density
variable {α β : Type*} {p q c : ℕ}

noncomputable def links (A : Finset α) (f : α → β → Prop) (b : β) : Finset α :=
  by classical exact A.filter (fun a => f a b)

theorem link {A : Finset α} {f : α → β → Prop} {a : α} {b : β} :
    a ∈ links A f b ↔ a ∈ A ∧ f a b := by
  classical
  exact mem_filter

theorem count (A : Finset α) (B : Finset β) (f : α → β → Prop) :
    ∑ b ∈ B, (links A f b).card = ∑ a ∈ A, (links B (flip f) a).card := by
  classical
  unfold links
  simp_rw [card_filter]
  rw [sum_comm]
  rfl

theorem select (A G : Finset α) (B : Finset β) (f g : α → β → Prop)
    (wide : p * (∑ a ∈ A, (links B (flip f) a).card) <
      q * (∑ a ∈ G, (links B (flip g) a).card)) :
    ∃ b ∈ B, p * (links A f b).card < q * (links G g b).card := by
  rw [← count, ← count, mul_sum, mul_sum] at wide
  by_contra! h
  exact (not_le_of_gt wide) (sum_le_sum h)

theorem preserve {A G : Finset α} (B : Finset β) (f : α → β → Prop)
    (sub : G ⊆ A) (dense : p*A.card < q*G.card) (pos : 0 < c)
    (reg : ∀ a ∈ A, (links B (flip f) a).card = c) :
    ∃ b ∈ B, p * (links A f b).card < q * (links G f b).card := by
  apply select
  have g : ∀ a ∈ G, (links B (flip f) a).card = c := fun a ha => reg _ (sub ha)
  rw [sum_congr rfl reg, sum_congr rfl g, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right dense pos

theorem contained {S : Finset α} {b : ℕ} (X : Finset α) (xs : X ⊆ S) :
    links (S.powersetCard b) (fun T => fun U => T ⊆ U) X = X.powersetCard b := by
  ext T
  simp only [link,mem_powersetCard]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans xs,h.2⟩,h.1⟩⟩

#print axioms count
#print axioms select
#print axioms preserve
#print axioms contained
end ExteriorReview.Density
