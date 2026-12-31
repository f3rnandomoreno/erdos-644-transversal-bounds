import WeightBridge

open Finset Cobertura
namespace CoverWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
  {V A L I F : Finset α} {k T w B : ℕ} {u μ : ℚ} {ω : α → ℚ}

/-- Optional refinement. Keep the identity e = u - a - u*s while bounding
the coefficient of s. This avoids replacing s + e by 1/4 at that step. -/
theorem Parameters.tangent {a s e : ℚ} (P : Parameters a u s e) :
    2 * (s + e) + (s + 2 * e) / (4 - s) ≤
      max ((18 + u - a) / 8) (5 * u / 2) * (1 - a / u) := by
  have den : 0 < 4 - s := by linarith only [P.reserve, P.quarter, P.zeroE]
  have mass : e = u - a - u * s := by
    rw [P.mass, mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ P.positive.ne']
  have au : a ≤ u := by linarith only [P.zeroE, mass, mul_nonneg P.positive.le P.zeroS]
  have h : (s + 2 * e) / (4 - s) ≤ e / 2 + s * (2 + u - a) / 8 := by
    apply (div_le_iff₀ den).mpr
    have q : 8 + 4 * e ≤ (4 - s) * (2 + u - a) := by
      have g : 2 ≤ 3 * u + a := by linarith only [au, P.rank]
      linarith only [mul_le_mul_of_nonneg_left g P.zeroS, mass]
    linarith only [mul_le_mul_of_nonneg_left q P.zeroS]
  let M := max ((18 + u - a) / 8) (5 * u / 2)
  have rem : 0 ≤ 1 - a / u - s := by linarith only [P.reserve, P.zeroE]
  have l := mul_le_mul_of_nonneg_right (show (18 + u - a) / 8 ≤ M from le_max_left ..) P.zeroS
  have r := mul_le_mul_of_nonneg_right (show 5 * u / 2 ≤ M from le_max_right ..) rem
  change _ ≤ M * (1 - a / u)
  linarith only [h, l, r, P.mass]

/-- At the same value of x, the first branch improves from denominator
1 - 128*x/73 to 1 - 160*x/(90+8*x). The second branch is unchanged. -/
def refined (a x : ℚ) : ℚ := min (a * (90 + 8 * x) / (90 - 152 * x)) (a + 8 * x / 5)

theorem refined_ratio {a s e x : ℚ} (P : Parameters a u s e) (xhi : x ≤ 1 / 4)
    (test : 4 * x ≤ 2 * (s + e) + (s + 2 * e) / (4 - s)) :
    refined a x ≤ u := by
  by_cases cheap : a + 8 * x / 5 ≤ u
  · exact min_le_of_right_le cheap
  have h := test.trans P.tangent
  rcases le_total (5 * u / 2) ((18 + u - a) / 8) with l | r
  · rw [max_eq_left l] at h
    have coeff : (18 + u - a) / 8 ≤ (90 + 8 * x) / 40 := by linarith only [cheap]
    have nn : 0 ≤ 1 - a / u := by linarith only [P.reserve, P.zeroS, P.zeroE]
    have g := mul_le_mul_of_nonneg_right
      (h.trans (mul_le_mul_of_nonneg_right coeff nn)) P.positive.le
    rw [mul_assoc ((90 + 8 * x) / 40), sub_mul, one_mul, div_mul_cancel₀ _ P.positive.ne'] at g
    apply min_le_of_left_le
    exact (div_le_iff₀ (by linarith only [xhi] : 0 < 90 - 152 * x)).mpr
      (by linarith only [g])
  · rw [max_eq_right r] at h
    have g := div_mul_cancel₀ a P.positive.ne'
    linarith only [h, g, cheap]

theorem refined_finite (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (cover : Fractional H V ω u) (rank : 3 * k ≤ 4 * T) :
    1 + refined ((T : ℚ) / k) ((T : ℚ) / k - 3 / 4 - 1 / k / 4) ≤ 1 + u := by
  obtain ⟨s, e, P, h⟩ := first_loss hp hr un cover rank
  obtain ⟨hk, tk⟩ := cover.range un hr
  have pk : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have ax : (T : ℚ) / k ≤ 1 := (div_le_iff₀ pk).mpr (by rw [one_mul]; exact_mod_cast tk)
  apply add_le_add_right
  exact refined_ratio P (by linarith only [ax, one_div_pos.mpr pk]) (by linarith only [h])

theorem refined_stronger {a x : ℚ} (ap : 0 < a) (lo : 0 < x) (hi : x ≤ 1 / 12) :
    a / (1 - 128 * x / 73) < a * (90 + 8 * x) / (90 - 152 * x) := by
  have d : 0 < 1 - 128 * x / 73 := by linarith only [hi]
  have e : 0 < 90 - 152 * x := by linarith only [hi]
  apply (div_lt_div_iff₀ d e).mpr
  have g : 0 < 5 - 32 * x := by linarith only [hi]
  linarith only [mul_pos (mul_pos ap lo) g]

theorem refined_endpoint : 1 + refined (5 / 6) (5 / 6 - 3 / 4) = 59 / 30 := by
  norm_num [refined, min_def]

#print axioms refined_finite
#print axioms refined_stronger
#print axioms refined_endpoint

end CoverWeights
