import WeightFinite

open Finset Cobertura
namespace CoverWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
  {V A L I F : Finset α} {k T w B : ℕ} {u μ : ℚ} {ω : α → ℚ}

/-- The two branches in the fractional obstruction, with the unit baseline
left out. Its second input allows a finite-size correction. -/
def branches (a x : ℚ) : ℚ :=
  min (a / (1 - 128 * x / 73)) (a + 8 * x / 5)

theorem split_ratio {a x : ℚ} (pu : 0 < u)
    (test : 4 * x ≤ max (73 / 32) (5 * u / 2) * (1 - a / u)) :
    a ≤ (1 - 128 * x / 73) * u ∨ a + 8 * x / 5 ≤ u := by
  have prod := mul_le_mul_of_nonneg_right test pu.le
  have div := div_mul_cancel₀ a pu.ne'
  rcases le_total (5 * u / 2) (73 / 32) with h | h
  · rw [max_eq_left h] at prod
    left
    linarith only [prod, div]
  · rw [max_eq_right h] at test
    right
    linarith only [test, div]

theorem finite_branches (cover : Fractional H V ω u) (un : ∀ F ∈ H, F.card = k)
    (hr : Resiste H (T + 1)) (tk : T ≤ k) (rank : 3 * k ≤ 4 * T) (hk : 0 < k)
    (tolerant : Tolerant H k T) :
    1 + branches ((T : ℚ) / k) ((T : ℚ) / k - 3 / 4 - 1 / k / 4) ≤ 1 + u := by
  obtain ⟨pu, h⟩ := ratio_reduction cover un hr tk rank hk tolerant
  have pk : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  let a := (T : ℚ) / k
  let x := a - 3 / 4 - 1 / k / 4
  have ax : a ≤ 1 := (div_le_iff₀ pk).mpr (by rw [one_mul]; exact_mod_cast tk)
  have dn : 0 < 1 - 128 * x / 73 := by
    unfold x
    linarith only [ax, one_div_pos.mpr pk]
  have test : 4 * x ≤ max (73 / 32) (5 * u / 2) * (1 - a / u) := by
    unfold x a
    linarith only [h]
  have res : branches a x ≤ u := by
    rcases split_ratio pu test with l | r
    · exact min_le_of_left_le ((div_le_iff₀ dn).mpr (by rw [mul_comm]; exact l))
    · exact min_le_of_right_le r
  exact add_le_add_right res 1

/-- Uniform finite modulus for the limit statement. Here a is T/k and y
is the putative limit of (T+1)/k. If δ bounds the shortfall y-a and
the mesh 1/k, the loss from the limiting bound is at most 4δ. -/
theorem branches_modulus {a y δ h : ℚ} (yn : y ≤ 5 / 6) (pu : 0 < u)
    (us : u ≤ 1) (ya : y ≤ a + δ) (hd : h ≤ δ) (dn : 0 ≤ δ)
    (test : 4 * a - 3 ≤ max (73 / 32) (5 * u / 2) * (1 - a / u) + h) :
    branches y (y - 3 / 4) ≤ u + 4 * δ := by
  have g : 4 * (a - 3 / 4 - h / 4) ≤ max (73 / 32) (5 * u / 2) * (1 - a / u) :=
    by linarith only [test]
  rcases split_ratio pu g with l | r
  · apply min_le_of_left_le
    apply (div_le_iff₀ (by linarith only [yn] : 0 < 1 - 128 * (y - 3 / 4) / 73)).mpr
    have q := mul_le_mul_of_nonneg_right ya pu.le
    have p := mul_le_mul_of_nonneg_right hd pu.le
    have n := mul_le_mul_of_nonneg_right us dn
    have t := mul_le_mul_of_nonneg_right yn dn
    linarith only [q, p, n, t, l, ya, dn]
  · exact min_le_of_right_le (by linarith only [r, ya, hd, dn])

/-- The modulus does not need the rank hypothesis. -/
theorem modulus_reduction (cover : Fractional H V ω u) (un : ∀ F ∈ H, F.card = k)
    (hr : Resiste H (T + 1)) (tk : T ≤ k) (hk : 0 < k) (tolerant : Tolerant H k T)
    {y δ : ℚ} (yn : y ≤ 5 / 6) (ya : y ≤ (T : ℚ) / k + δ) (hd : 1 / (k : ℚ) ≤ δ) :
    1 + branches y (y - 3 / 4) ≤ 1 + u + 4 * δ := by
  have pk : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have dn := (one_div_pos.mpr pk).le.trans hd
  by_cases rank : 3 * k ≤ 4 * T
  · obtain ⟨pu, test⟩ := ratio_reduction cover un hr tk rank hk tolerant
    linarith only [branches_modulus yn pu cover.small ya hd dn test]
  · have ar : (T : ℚ) / k ≤ 3 / 4 := by
      have g : 4 * (T : ℚ) ≤ 3 * k := by exact_mod_cast (show 4 * T ≤ 3 * k by omega)
      exact (div_le_iff₀ pk).mpr (by linarith only [g])
    have au : (T : ℚ) / k ≤ u := by
      by_cases t : 0 < T
      · obtain ⟨A, L, μ, w, D⟩ := select_frame cover un hr tk t
        exact (div_le_iff₀ pk).mpr (by rw [mul_comm]; exact D.product cover)
      · obtain ⟨G, hg, _⟩ := hr ∅ (by simp)
        rw [show T = 0 by omega, Nat.cast_zero, zero_div]
        exact cover.nonneg_u hg
    have h : branches y (y - 3 / 4) ≤ y + 8 * (y - 3 / 4) / 5 := min_le_right ..
    linarith only [h, ya, ar, au, dn]

theorem endpoint : 1 + branches (5 / 6) (5 / 6 - 3 / 4) = 59 / 30 := by
  norm_num [branches, min_def]

theorem stronger {y : ℚ} (lo : 3 / 4 < y) (hi : y ≤ 5 / 6) :
    1 + 5 * y / (11 - 8 * y) < 1 + branches y (y - 3 / 4) := by
  have d : 0 < 11 - 8 * y := by linarith only [hi]
  have e : 0 < 1 - 128 * (y - 3 / 4) / 73 := by linarith only [hi]
  apply add_lt_add_right
  apply lt_min
  · apply (div_lt_div_iff₀ d e).mpr
    have yp : 0 < y := by linarith only [lo]
    linarith only [mul_pos (sub_pos.mpr lo) yp]
  · apply (div_lt_iff₀ d).mpr
    have q : y + 8 * (y - 3 / 4) / 5 < 1 := by linarith only [hi]
    linarith only [mul_pos (sub_pos.mpr lo) (sub_pos.mpr q)]

#print axioms modulus_reduction
#print axioms stronger
#print axioms endpoint

end CoverWeights
