import ChordModulus

open Finset Cobertura
namespace CoverWeights.Chord

/-- Rational epsilon form, with no minimization or attainment assumption.
The finite ground set, rank and cover may all vary. The mesh condition
encodes the asymptotic range. -/
theorem eventual {α : Type*} [DecidableEq α] {H : ℕ → Set (Finset α)}
    {V : ℕ → Finset α} {k T : ℕ → ℕ} {ω : ℕ → α → ℚ} {y : ℚ}
    (hp : ∀ n, P7 (H n)) (hr : ∀ n, Resiste (H n) (T n + 1))
    (un : ∀ n, ∀ F ∈ H n, F.card = k n)
    (inside : ∀ n, ∀ F ∈ H n, F ⊆ V n)
    (nonneg : ∀ n, ∀ x ∈ V n, 0 ≤ ω n x)
    (covers : ∀ n, ∀ F ∈ H n, 1 ≤ ∑ x ∈ F, ω n x)
    (hi : y ≤ 11 / 13)
    (lower : ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, y ≤ ((T n : ℚ) + 1) / k n + ε)
    (mesh : ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, 1 / (k n : ℚ) ≤ ε) :
    ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N,
      1 + threshold y ≤ (∑ x ∈ V n, ω n x) + ε := by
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
  have g := modulus (hp n) (hr n) (un n) (inside n) (nonneg n) (covers n)
    hi shortfall step
  linarith only [g]

/-- Initial growth is exactly 5/2, with a positive quadratic correction. -/
theorem excess {x : ℚ} (lo : 0 ≤ x) (hi : x ≤ 1 / 52) :
    1 + threshold (3 / 4 + x) = 7 / 4 + 5 * x / (2 * (1 - 2 * x)) := by
  rw [left (by linarith only [lo]) (by linarith only [hi])]
  have d : 5 - 4 * (3 / 4 + x) = 2 * (1 - 2 * x) := by ring
  have pos : 0 < 2 * (1 - 2 * x) := by linarith only [hi]
  rw [d]
  apply mul_right_cancel₀ pos.ne'
  rw [add_mul, add_mul (7 / 4), div_mul_cancel₀ _ pos.ne', div_mul_cancel₀ _ pos.ne']
  ring

#print axioms eventual
#print axioms excess
end CoverWeights.Chord
