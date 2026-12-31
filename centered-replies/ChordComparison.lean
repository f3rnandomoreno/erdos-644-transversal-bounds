import ChordModulus
import WeightSharpen

namespace CoverWeights.Chord

/-- Strict improvement over the preceding tangent bound before its
linear branch takes over. -/
theorem gain {y : ℚ} (lo : 3 / 4 < y) (hi : y < 17 / 21) :
    1 + refined y (y - 3 / 4) < 1 + threshold y := by
  let x := y - 3 / 4
  have pos : 0 < x := sub_pos.mpr lo
  have lim : x < 5 / 84 := by unfold x; linarith only [hi]
  have dy : 0 < 5 - 4 * y := by linarith only [hi]
  have dx : 0 < 90 - 152 * x := by linarith only [lim]
  have py : 0 < y := by linarith only [lo]
  have eq : x = y - 3 / 4 := rfl
  have first : y * (90 + 8 * x) / (90 - 152 * x) < 2 * y / (5 - 4 * y) := by
    apply (div_lt_div_iff₀ dx dy).mpr
    have d : 5 - 4 * y = 2 - 4 * x := by linarith only [eq]
    rw [d]
    linarith only [mul_pos py pos, mul_pos py (mul_pos pos pos)]
  have second : y * (90 + 8 * x) / (90 - 152 * x) < (13 * y - 6) / 5 := by
    apply (div_lt_iff₀ dx).mpr
    have d : y = x + 3 / 4 := by linarith only [eq]
    rw [d]
    linarith only [mul_pos pos (sub_pos.mpr lim)]
  apply add_lt_add_right
  exact lt_of_le_of_lt (min_le_left ..) (lt_min first second)

/-- At and beyond 17/21 the two scalar functions coincide. This describes
the scalar comparison up to 11/13. The earlier uniform limit theorem had
the smaller upper endpoint 5/6. -/
theorem shared {y : ℚ} (lo : 17 / 21 ≤ y) (hi : y ≤ 11 / 13) :
    1 + refined y (y - 3 / 4) = 1 + threshold y := by
  let x := y - 3 / 4
  have eq : x = y - 3 / 4 := rfl
  have pos : 0 ≤ x := by linarith only [lo, eq]
  have lim : 5 / 84 ≤ x := by linarith only [lo, eq]
  have dx : 0 < 90 - 152 * x := by linarith only [hi, eq]
  have aff : y + 8 * x / 5 ≤ y * (90 + 8 * x) / (90 - 152 * x) := by
    apply (le_div_iff₀ dx).mpr
    have d : y = x + 3 / 4 := by linarith only [eq]
    rw [d]
    linarith only [mul_nonneg pos (sub_nonneg.mpr lim)]
  rw [right (by linarith only [lo]) hi]
  change 1 + min (y * (90 + 8 * x) / (90 - 152 * x)) (y + 8 * x / 5) = _
  rw [min_eq_right aff]
  linarith only [eq]

#print axioms gain
#print axioms shared
end CoverWeights.Chord
