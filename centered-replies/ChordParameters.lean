import ChordMass

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J : Finset α} {k T w : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

/-- Extra slope needed in the second branch. -/
def drift (u : ℚ) : ℚ := max 0 (5 * u - 4)

theorem drift_range (us : u ≤ 1) : 0 ≤ drift u ∧ drift u ≤ 1 :=
  ⟨le_max_left .., max_le (by norm_num) (by linarith only [us])⟩

theorem width_ineq {a : ℚ} (P : Parameters a u s e) (ak : a * k = T)
    (rank : 3 * k + 2 ≤ 4 * T) :
    (T : ℚ) - k + 3 * k * (s + e) + 1 ≤ T * drift u := by
  have rank' : 3 * (k : ℚ) + 2 ≤ 4 * T := by exact_mod_cast rank
  have pos := P.positive
  have r := mul_le_mul_of_nonneg_right P.reserve (Nat.cast_nonneg k)
  rw [sub_mul, one_mul, div_mul_eq_mul_div, ak] at r
  have a1 : (23 : ℚ) / 3 ≤ 5 * u + 3 / u := by
    apply le_of_mul_le_mul_right _ pos
    rw [add_mul, div_mul_cancel₀ _ pos.ne']
    linarith only [sq_nonneg (30 * u - 23)]
  have a2 := mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg T)
  have a3 := mul_le_mul_of_nonneg_left (show 5 * u - 4 ≤ drift u from le_max_right ..)
    (Nat.cast_nonneg T)
  have id : (T : ℚ) * (3 / u) = 3 * (T / u : ℚ) := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (T : ℚ) 3]
  rw [mul_add, id] at a2
  linarith only [rank', r, a2, a3]

theorem envelope_ineq {a : ℚ} (P : Parameters a u s e) :
    2 * (s + e) + (e + s * drift u) / 2 ≤
      max (2 * (1 - a / u)) (5 * (u - a) / 2) := by
  have eq := P.mass
  rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ P.positive.ne'] at eq
  by_cases sm : 5 * u ≤ 4
  · have zero : drift u = 0 := max_eq_left (sub_nonpos.mpr sm)
    rw [zero, mul_zero]
    apply le_max_of_le_left
    have r : 0 ≤ 1 - a / u - s := by linarith only [P.reserve, P.zeroE]
    linarith only [P.mass, mul_le_mul_of_nonneg_right sm r]
  · have pos : drift u = 5 * u - 4 := max_eq_right (by linarith only [sm])
    rw [pos]
    apply le_max_of_le_right
    linarith only [eq]

/-- The nonzero integer tolerance can be read from the two actual defects. -/
theorem whole_tolerance {p m : ℕ} {R : ℚ} (nn : 1 ≤ R)
    (lo : (k : ℚ) + p - 2 * m ≤ R) (hi : 2 * (m : ℚ) - k - p - w ≤ R) :
    ∃ η : ℕ, 0 < w + η ∧ k + p ≤ 2 * m + η ∧ 2 * m ≤ k + p + w + η ∧
      (η : ℚ) ≤ R := by
  have gap {i j : ℕ} (h : (i : ℚ) - j ≤ R) : ((i - j : ℕ) : ℚ) ≤ R := by
    by_cases small : j ≤ i
    · rw [Nat.cast_sub small]
      exact h
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
      linarith only [nn]
  refine ⟨max 1 (max (k + p - 2 * m) (2 * m - (k + p + w))), by omega,
    by omega, by omega, ?_⟩
  rw [Nat.cast_max, Nat.cast_one, Nat.cast_max]
  refine max_le nn (max_le (gap ?_) (gap ?_)) <;> push_cast <;> linarith only [lo, hi]

#print axioms width_ineq
#print axioms envelope_ineq
#print axioms whole_tolerance
end CoverWeights.Chord
