import WeightBridge

open Finset Cobertura
namespace CoverWeights

/-- Rational epsilon form of the intermediate bound. No optimization hypothesis on
the covers is needed. The ambient type may be infinite and the finite
ground sets may vary with n. -/
theorem eventual_bound {α : Type*} [DecidableEq α] {H : ℕ → Set (Finset α)}
    {V : ℕ → Finset α} {k T : ℕ → ℕ} {ω : ℕ → α → ℚ} {y : ℚ}
    (hp : ∀ n, P7 (H n)) (hr : ∀ n, Resiste (H n) (T n + 1))
    (un : ∀ n, ∀ F ∈ H n, F.card = k n)
    (inside : ∀ n, ∀ F ∈ H n, F ⊆ V n)
    (nonneg : ∀ n, ∀ x ∈ V n, 0 ≤ ω n x)
    (covers : ∀ n, ∀ F ∈ H n, 1 ≤ ∑ x ∈ F, ω n x)
    (yn : y ≤ 5 / 6)
    (lower : ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, y ≤ ((T n : ℚ) + 1) / k n + ε)
    (mesh : ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, 1 / (k n : ℚ) ≤ ε) :
    ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N,
      1 + branches y (y - 3 / 4) ≤ (∑ x ∈ V n, ω n x) + ε := by
  intro ε pos
  have sm : 0 < ε / 8 := by linarith only [pos]
  obtain ⟨N, hl⟩ := lower (ε / 8) sm
  obtain ⟨M, hm⟩ := mesh (ε / 8) sm
  refine ⟨max N M, ?_⟩
  intro n hn
  have l := hl n (by omega)
  rw [add_div] at l
  have h := hm n (by omega)
  have shortfall : y ≤ (T n : ℚ) / k n + ε / 4 := by linarith only [l, h]
  have step : 1 / (k n : ℚ) ≤ ε / 4 := by linarith only [h, pos]
  have g := first_loss_modulus (hp n) (hr n) (un n) (inside n) (nonneg n) (covers n)
    yn shortfall step
  linarith only [g]

#print axioms eventual_bound

end CoverWeights
