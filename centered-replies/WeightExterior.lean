import WeightProfile

open Finset Cobertura
namespace CoverWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
  {V A L I F : Finset α} {k T w B : ℕ} {u μ : ℚ} {ω : α → ℚ}

/-- The only information from the anchored theorem needed for the weight estimate. -/
def Anchored (H : Set (Finset α)) (k T : ℕ) : Prop :=
  ∀ {A Y : Finset α} {w : ℕ}, 3 * k ≤ 4 * T → A ∈ H → A ⊆ Y →
    Y.card = k + T → (∀ F ∈ H, (F \ Y).card ≤ w) → 8 * T ≤ 6 * k + 5 * w + 2

/-- Rational form of the top-weight reduction, including the low-rank and T = 0 cases. -/
theorem exterior_reduction (cover : Fractional H V ω u) (un : ∀ F ∈ H, F.card = k)
    (hr : Resiste H (T + 1)) (tk : T ≤ k) (anchor : Anchored H k T) :
    (8 * u + 5) * T ≤ (11 * k + 2) * u := by
  obtain ⟨G, hg, _⟩ := hr ∅ (by simp)
  have nn := cover.nonneg_u hg
  by_cases t : 0 < T
  · obtain ⟨A, L, μ, w, D⟩ := select_frame cover un hr tk t
    have cs : 8 * T ≤ 6 * k + 5 * w + 2 := by
      by_cases rank : 3 * k ≤ 4 * T
      · exact anchor rank D.anchor subset_union_left D.core_card D.exterior
      · omega
    have cr : 8 * (T : ℚ) ≤ 6 * k + 5 * w + 2 := by exact_mod_cast cs
    have g := mul_le_mul_of_nonneg_right cr nn
    linarith only [g, D.exterior_product cover un]
  · have eq : T = 0 := by omega
    rw [eq, Nat.cast_zero, mul_zero]
    exact mul_nonneg (by linarith only [Nat.cast_nonneg (α := ℚ) k]) nn

theorem weight_bound_of_anchored (cover : Fractional H V ω u)
    (un : ∀ F ∈ H, F.card = k) (hr : Resiste H (T + 1)) (tk : T ≤ k)
    (anchor : Anchored H k T) :
    ((T : ℚ) + 1) ≤ ((11 * k + 10) * u + 5) / (8 * u + 5) := by
  obtain ⟨G, hg, _⟩ := hr ∅ (by simp)
  apply (le_div_iff₀ (by linarith only [cover.nonneg_u hg] : 0 < 8 * u + 5)).mpr
  linarith only [exterior_reduction cover un hr tk anchor]

#print axioms weight_bound_of_anchored

end CoverWeights
