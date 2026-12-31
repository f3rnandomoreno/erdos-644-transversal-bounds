import WeightBridge

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J : Finset α} {k T w : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

/-!
A discrete chord argument for fractional covers of total at most two.
Research directed by Fernando Moreno Ruiz. Proof and formalization by
OpenAI Codex with its native agents.
-/

/-- Starting with the entire set, erase a largest deficiency while the
score exceeds the target by more than one. Each decrement is at most two. -/
theorem first_cut {d : α → ℚ} {x : ℚ} (xn : 0 ≤ x)
    (nn : ∀ i ∈ A, 0 ≤ d i)
    (full : x - 1 ≤ 2 * (A.card : ℚ) - ∑ i ∈ A, d i) :
    ∃ I ⊆ A, x - 1 ≤ 2 * (I.card : ℚ) - ∑ i ∈ I, d i ∧
      2 * (I.card : ℚ) - (∑ i ∈ I, d i) ≤ x + 1 ∧
      ∀ i ∈ I, ∀ j ∈ A \ I, d i ≤ d j := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : 2 * (A.card : ℚ) - (∑ i ∈ A, d i) ≤ x + 1
    · exact ⟨A, Subset.refl _, full, h, by simp⟩
    have ne : A.Nonempty := by
      by_contra! empty
      rw [empty, card_empty, Nat.cast_zero, sum_empty] at h
      linarith only [h, xn]
    obtain ⟨y, hy, large⟩ := exists_max_image A d ne
    have step : x - 1 ≤ 2 * ((A.erase y).card : ℚ) - ∑ i ∈ A.erase y, d i := by
      have g : ((A.erase y).card : ℚ) + 1 = A.card := by
        exact_mod_cast card_erase_add_one hy
      linarith only [h, g, sum_erase_add A d hy, nn y hy]
    obtain ⟨I, sub, lo, hi, best⟩ := ih (A.erase y) (erase_ssubset hy)
      (fun i a => nn i (mem_of_mem_erase a)) step
    refine ⟨I, sub.trans (erase_subset y A), lo, hi, ?_⟩
    intro i ai j aj
    by_cases jy : j = y
    · rw [jy]
      exact large i (mem_of_mem_erase (sub ai))
    obtain ⟨ja, ni⟩ := mem_sdiff.mp aj
    exact best i ai j (mem_sdiff.mpr ⟨mem_erase.mpr ⟨jy, ja⟩, ni⟩)

/-- The slope at a cut, with zero used when the initial set is empty. -/
theorem cutoff {d : α → ℚ} (sub : I ⊆ A) (nn : ∀ i ∈ A, 0 ≤ d i)
    (order : ∀ i ∈ I, ∀ j ∈ A \ I, d i ≤ d j) :
    ∃ t : ℚ, 0 ≤ t ∧ (∀ i ∈ I, d i ≤ t) ∧ (∀ j ∈ A \ I, t ≤ d j) := by
  by_cases ne : I.Nonempty
  · obtain ⟨i, hi, best⟩ := exists_max_image I d ne
    exact ⟨d i, nn i (sub hi), best, order i hi⟩
  have empty : I = ∅ := not_nonempty_iff_eq_empty.mp ne
  exact ⟨0, le_rfl, by simp [empty], fun j aj => nn j (mem_sdiff.mp aj).1⟩

#print axioms first_cut
#print axioms cutoff
end CoverWeights.Chord
