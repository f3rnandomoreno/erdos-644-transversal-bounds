import ThresholdPrice

/- Fernando Moreno Ruiz, R9. OpenAI Codex. The resulting finite inequality. -/

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J G Z : Finset α} {k T w B : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

theorem two_thresholds (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (C : Fractional H V ω u) (hu : 4 / 5 ≤ u) (rk : 3 * k + 2 ≤ 4 * T) :
    (668 - 540 * u) * (4 * (T : ℚ) - 3 * k - 1) + 3 * (5 * u - 4) ≤
      (1682 - 1365 * u) * (k * u - T) := by
  obtain ⟨hk, tk⟩ := C.range un hr
  obtain ⟨A, L, μ, w, D⟩ := select_frame C un hr tk (by omega)
  obtain ⟨s, e, hs, he, hw, P⟩ := D.parameters C un (by omega) hk
  have one := tilt_price hp hr un D C hu rk hs he hw P
  have two := reserve_price hp hr un D C hu rk hs he hw P
  have pos : 0 ≤ 43 - 39 * u := by linarith only [C.small]
  have nn : 0 ≤ 5 * u - 4 := by linarith only [hu]
  linarith only [mul_le_mul_of_nonneg_left one pos, mul_le_mul_of_nonneg_left two nn]

/-- At every mass above 9/5 the uniform high-mass estimate strictly improves
the former second branch, even if k*u = T would be allowed. -/
theorem strict_branch (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (C : Fractional H V ω u) (hu : 4 / 5 < u) (rk : 3 * k + 2 ≤ 4 * T) :
    13 * (T : ℚ) < (6 + 5 * u) * k + 2 := by
  have one := two_thresholds hp hr un C hu.le rk
  have low : 3 * (k : ℚ) + 2 ≤ 4 * T := by exact_mod_cast rk
  have pos : 0 < 1682 - 1365 * u := by linarith only [C.small]
  by_contra! no
  linarith only [one, hu, mul_le_mul_of_nonneg_left no pos.le,
    mul_le_mul_of_nonneg_left low (show 0 ≤ 5*u-4 by linarith only [hu])]

#print axioms two_thresholds
#print axioms strict_branch
end CoverWeights.Chord
