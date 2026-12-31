import ThresholdBound

/- Fernando Moreno Ruiz, R9. OpenAI Codex. An explicit finite modulus for
the endpoint 5/6. A nonnegative D can absorb any shortfall from that ratio. -/

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J G Z : Finset α} {k T w B : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

set_option maxHeartbeats 1500000 in
theorem endpoint_cover (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (C : Fractional H V ω u) {D : ℕ} (above : 5 * k ≤ 6 * T + D) :
    1403 * (k : ℚ) ≤ 1450 * k * u + 754 * D + 696 := by
  obtain ⟨hk, tk⟩ := C.range un hr
  have pk : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have cap : (T : ℚ) ≤ k := by exact_mod_cast tk
  have gap : 5 * (k : ℚ) ≤ 6 * T + D := by exact_mod_cast above
  have dn : (0 : ℚ) ≤ D := Nat.cast_nonneg _
  obtain ⟨A, ha, _⟩ := hr ∅ (by simp)
  have vn := C.nonneg_u ha
  by_cases hu : 4/5 ≤ u
  · by_cases rk : 3 * k + 2 ≤ 4 * T
    · have h := two_thresholds hp hr un C hu rk
      have low : 3 * (k : ℚ) + 2 ≤ 4 * T := by exact_mod_cast rk
      have old := (branches hp hr un C).2 hu
      have piece : 29 * (k : ℚ) - 30 * k * u ≤ 13 * D + 12 := by linarith only [old, gap]
      let x : ℚ := 4 * T - 3 * k - 1
      have xn : 0 ≤ x := by unfold x; linarith only [low]
      have xk : x ≤ k := by unfold x; linarith only [cap]
      have lift : (29 - 30 * u) * x ≤ 13 * D + 12 := by
        by_cases pos : 0 ≤ 29 - 30 * u
        · linarith only [piece, mul_le_mul_of_nonneg_left xk pos]
        · linarith only [dn, mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge pos) xn]
      have ratio : 292 * x ≤ 725 * (k * u - T) + 13 * D + 12 := by
        have big : 236 ≤ 1682 - 1365 * u := by linarith only [C.small]
        apply le_of_mul_le_mul_left _ (show 0 < 1682 - 1365 * u by linarith only [big])
        have m := mul_le_mul_of_nonneg_right big
          (show (0 : ℚ) ≤ 13 * D + 12 by linarith only [dn])
        unfold x at lift ⊢
        linarith only [lift, m, h, hu]
      unfold x at ratio
      linarith only [ratio, gap, dn]
    · have q := mul_le_mul_of_nonneg_right hu pk.le
      have cost : 243 * (k : ℚ) ≤ 754 * D + 696 := by
        exact_mod_cast (show 243 * k ≤ 754 * D + 696 by omega)
      linarith only [q, cost]
  · have us : u ≤ 4/5 := le_of_not_ge hu
    have old := (branches hp hr un C).1 us
    have g := mul_le_mul_of_nonneg_left gap vn
    have d := mul_le_mul_of_nonneg_right us dn
    linarith only [old, gap, g, d, us, pk]

theorem endpoint_uniform (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (inside : ∀ F ∈ H, F ⊆ V) (nonneg : ∀ x ∈ V, 0 ≤ ω x)
    (covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x) {D : ℕ} (above : 5 * k ≤ 6 * T + D) :
    2853 * (k : ℚ) ≤ 1450 * k * (∑ x ∈ V, ω x) + 754 * D + 696 := by
  have kn : (0 : ℚ) ≤ k := Nat.cast_nonneg _
  have dn : (0 : ℚ) ≤ D := Nat.cast_nonneg _
  by_cases low : (∑ x ∈ V, ω x) ≤ 2
  · have C : Fractional H V ω ((∑ x ∈ V, ω x) - 1) :=
      ⟨inside, nonneg, covers, by ring, by linarith only [low]⟩
    linarith only [endpoint_cover hp hr un C above]
  · linarith only [kn, dn, mul_le_mul_of_nonneg_left (le_of_not_ge low) kn]

#print axioms endpoint_uniform
end CoverWeights.Chord
