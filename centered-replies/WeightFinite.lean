import WeightRound

open Finset Cobertura
namespace CoverWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
  {V A L I F : Finset α} {k T w B : ℕ} {u μ : ℚ} {ω : α → ℚ}

/-- The finite two-parameter reduction. Using the integer tolerance from the
actual reply permits the error 1/k in place of 2/k. -/
theorem finite_reduction (cover : Fractional H V ω u) (un : ∀ F ∈ H, F.card = k)
    (hr : Resiste H (T + 1)) (tk : T ≤ k) (rank : 3 * k ≤ 4 * T) (hk : 0 < k)
    (tolerant : Tolerant H k T) :
    ∃ s e : ℚ, Parameters ((T : ℚ) / k) u s e ∧
      4 * ((T : ℚ) / k) - 3 ≤ 2 * (s + e) + (s + 2 * e) / (4 - s) + 1 / k := by
  obtain ⟨A, L, μ, w, D⟩ := select_frame cover un hr tk (by omega)
  obtain ⟨s, e, hs, he, hw, P⟩ := D.parameters cover un rank hk
  have pk : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have ak : ((T : ℚ) / k) * k = T := div_mul_cancel₀ _ pk.ne'
  obtain ⟨B, bt, lo, hi⟩ := P.balanced hk ak
  obtain ⟨F, hf, vb, mb, ret⟩ := D.first_reply cover hr tk bt
  have deficit := D.deficit cover hs he ret
  have nd : 0 ≤ (s + 2 * e) / (4 - s) :=
    div_nonneg (by linarith only [P.zeroS, P.zeroE])
      (by linarith only [P.reserve, P.quarter, P.zeroE])
  obtain ⟨η, pos, l, h, size⟩ := integer_tolerance (D.lost (un F hf)) vb mb
    (D.exterior F hf) deficit lo hi nd
  have bound := tolerant D.anchor subset_union_left D.core_card D.exterior hf l h pos
  have cast : 4 * (T : ℚ) ≤ 3 * k + 2 * w + η := by exact_mod_cast bound
  refine ⟨s, e, P, ?_⟩
  apply le_of_mul_le_mul_right _ pk
  rw [sub_mul, add_mul, mul_assoc 4, ak, div_mul_cancel₀ _ pk.ne']
  linarith only [cast, hw, size]

/-- The scalar elimination from the two-parameter reduction. -/
theorem Parameters.eliminate {a s e : ℚ} (P : Parameters a u s e) :
    2 * (s + e) + (s + 2 * e) / (4 - s) ≤
      max (73 / 32) (5 * u / 2) * (1 - a / u) := by
  have ss : s + e ≤ 1 / 4 := P.reserve.trans P.quarter
  have den : 0 < 4 - s := by linarith only [ss, P.zeroE]
  have h : (s + 2 * e) / (4 - s) ≤ e / 2 + 9 * s / 32 := by
    apply (div_le_iff₀ den).mpr
    have q : 16 * e + 9 * s ≤ 4 := by linarith only [ss, P.zeroS]
    linarith only [mul_le_mul_of_nonneg_left q P.zeroS]
  let M := max (73 / 32) (5 * u / 2)
  have rem : 0 ≤ 1 - a / u - s := by linarith only [P.reserve, P.zeroE]
  have l := mul_le_mul_of_nonneg_right (show 73 / 32 ≤ M from le_max_left ..) P.zeroS
  have r := mul_le_mul_of_nonneg_right (show 5 * u / 2 ≤ M from le_max_right ..) rem
  change _ ≤ M * (1 - a / u)
  linarith only [h, l, r, P.mass]

theorem ratio_reduction (cover : Fractional H V ω u) (un : ∀ F ∈ H, F.card = k)
    (hr : Resiste H (T + 1)) (tk : T ≤ k) (rank : 3 * k ≤ 4 * T) (hk : 0 < k)
    (tolerant : Tolerant H k T) :
    0 < u ∧ 4 * ((T : ℚ) / k) - 3 ≤
      max (73 / 32) (5 * u / 2) * (1 - ((T : ℚ) / k) / u) + 1 / k := by
  obtain ⟨s, e, P, h⟩ := finite_reduction cover un hr tk rank hk tolerant
  exact ⟨P.positive, h.trans (add_le_add_left P.eliminate _)⟩

#print axioms ratio_reduction

end CoverWeights
