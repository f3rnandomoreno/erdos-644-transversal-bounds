import WeightParameters

namespace CoverWeights

variable {a u s e d : ℚ} {k T w B m p v : ℕ}

/-- A nearest integer can be chosen in the prescribed closed interval. -/
theorem nearest {x : ℚ} (nn : 0 ≤ x) (le : x ≤ T) :
    ∃ B : ℕ, B ≤ T ∧ x - 1 / 2 ≤ B ∧ (B : ℚ) ≤ x + 1 / 2 := by
  induction T with
  | zero =>
    rw [Nat.cast_zero] at le
    exact ⟨0, le_rfl, by norm_num; linarith, by norm_num; linarith⟩
  | succ T ih =>
    rw [Nat.cast_succ] at le
    by_cases h : x ≤ T
    · obtain ⟨B, bt, lo, hi⟩ := ih h
      exact ⟨B, Nat.le_succ_of_le bt, lo, hi⟩
    · by_cases g : x - 1 / 2 ≤ T
      · exact ⟨T, Nat.le_succ _, g, by linarith⟩
      · refine ⟨T + 1, le_rfl, ?_, ?_⟩ <;> rw [Nat.cast_add, Nat.cast_one] <;> linarith

theorem Parameters.balanced (P : Parameters a u s e)
    (hk : 0 < k) (ak : a * k = T) :
    ∃ B : ℕ, B ≤ T ∧
      (k : ℚ) - 2 * B + B * s + k * e ≤ k * ((s + 2 * e) / (4 - s)) + 1 ∧
      2 * (B : ℚ) - k ≤ k * ((s + 2 * e) / (4 - s)) + 1 := by
  let b := (2 + e) / (4 - s)
  have ss : s + e ≤ 1 / 4 := P.reserve.trans P.quarter
  have den : 0 < 4 - s := by linarith only [ss, P.zeroE]
  have lo : 1 / 2 ≤ b := (le_div_iff₀ den).mpr (by linarith only [P.zeroS, P.zeroE])
  have hi : b ≤ 3 / 5 := (div_le_iff₀ den).mpr (by linarith only [ss, P.zeroS])
  have pk : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have bt : b * k ≤ T := by
    rw [← ak]
    exact mul_le_mul_of_nonneg_right (by linarith only [hi, P.rank]) pk.le
  have defb : b * (4 - s) = 2 + e := div_mul_cancel₀ _ den.ne'
  have defd : 2 * b - 1 = (s + 2 * e) / (4 - s) := by
    apply (eq_div_iff den.ne').mpr
    linarith only [defb]
  obtain ⟨B, bound, l, h⟩ := nearest (mul_nonneg (by linarith only [lo] : 0 ≤ b) pk.le) bt
  rw [← defd]
  have rem := mul_le_mul_of_nonneg_right l (by linarith only [ss, P.zeroE] : 0 ≤ 2 - s)
  have rel := congrArg (fun z : ℚ => k * z) defb
  exact ⟨B, bound, by linarith only [rem, rel, P.zeroS], by linarith only [h]⟩

private theorem cast_gap {m n : ℕ} {R : ℚ}
    (h : (m : ℚ) - n ≤ R) (nn : 0 ≤ R) : ((m - n : ℕ) : ℚ) ≤ R := by
  by_cases le : n ≤ m
  · rw [Nat.cast_sub le]
    exact h
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    exact nn

/-- Use the actual integer gaps. This saves one unit over taking a ceiling
before adding the rounding loss. -/
theorem integer_tolerance (lost : v = m + p) (vb : B ≤ v) (mb : m ≤ B)
    (pw : p ≤ w) (deficit : (B : ℚ) - m ≤ B * s + k * e)
    (lo : (k : ℚ) - 2 * B + B * s + k * e ≤ k * d + 1)
    (hi : 2 * (B : ℚ) - k ≤ k * d + 1) (nd : 0 ≤ d) :
    ∃ η : ℕ, 0 < w + η ∧ k + p ≤ 2 * v + η ∧ 2 * v ≤ k + p + w + η ∧
      (η : ℚ) ≤ k * d + 1 := by
  have ub : (1 : ℚ) ≤ k * d + 1 := by
    linarith only [mul_nonneg (Nat.cast_nonneg k) nd]
  have nn : (0 : ℚ) ≤ k * d + 1 := by linarith only [ub]
  have l : ((k + p : ℕ) : ℚ) - ((2 * v : ℕ) : ℚ) ≤ k * d + 1 := by
    have vl : (v : ℚ) = m + p := by exact_mod_cast lost
    have bv : (B : ℚ) ≤ v := by exact_mod_cast vb
    push_cast
    linarith only [vl, bv, deficit, lo]
  have h : ((2 * v : ℕ) : ℚ) - ((k + p + w : ℕ) : ℚ) ≤ k * d + 1 := by
    have vl : (v : ℚ) = m + p := by exact_mod_cast lost
    have bm : (m : ℚ) ≤ B := by exact_mod_cast mb
    have wp : (p : ℚ) ≤ w := by exact_mod_cast pw
    push_cast
    linarith only [vl, bm, wp, hi]
  refine ⟨max 1 (max (k + p - 2 * v) (2 * v - (k + p + w))), by omega,
    by omega, by omega, ?_⟩
  rw [Nat.cast_max, Nat.cast_one, Nat.cast_max]
  exact max_le ub (max_le (cast_gap l nn) (cast_gap h nn))

#print axioms Parameters.balanced
#print axioms integer_tolerance

end CoverWeights
