import ChordCenter

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J : Finset α} {k T w : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

/-- Finite fractional obstruction. The restricted range concerns only the
choice of slope. The estimate itself applies without a lower rank hypothesis. -/
theorem bound (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (C : Fractional H V ω u) :
    4 * ((T : ℚ) / k) - 3 ≤
      max (2 * (1 - ((T : ℚ) / k) / u)) (5 * (u - (T : ℚ) / k) / 2) + 1 / k := by
  obtain ⟨hk, tk⟩ := C.range un hr
  have pk : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  by_cases rk : 3 * k + 2 ≤ 4 * T
  · obtain ⟨A, L, μ, w, D⟩ := select_frame C un hr tk (by omega)
    obtain ⟨s, e, hs, he, hw, P⟩ := D.parameters C un (by omega) hk
    obtain ⟨F, hf, η, pos, a, b, cost⟩ := centered D C un hr rk hk hs he hw P
    have pay := tolerant_of_P7 hp hr un tk D.anchor subset_union_left D.core_card
      D.exterior hf a b pos
    have cast : 4 * (T : ℚ) ≤ 3 * k + 2 * w + η := by exact_mod_cast pay
    have env := mul_le_mul_of_nonneg_left (envelope_ineq P) pk.le
    apply le_of_mul_le_mul_right _ pk
    rw [sub_mul, add_mul, mul_assoc 4, div_mul_cancel₀ _ pk.ne',
      div_mul_cancel₀ _ pk.ne']
    linarith only [cast, cost, env]
  · have prod : (T : ℚ) ≤ k * u := by
      by_cases t : 0 < T
      · obtain ⟨A, L, μ, w, D⟩ := select_frame C un hr tk t
        exact D.product C
      obtain ⟨F, hf, _⟩ := hr ∅ (by simp)
      rw [show T = 0 by omega, Nat.cast_zero]
      exact mul_nonneg pk.le (C.nonneg_u hf)
    have au : (T : ℚ) / k ≤ u := (div_le_iff₀ pk).mpr (by rw [mul_comm]; exact prod)
    have small : 4 * (T : ℚ) ≤ 3 * k + 1 := by exact_mod_cast (show 4 * T ≤ 3 * k + 1 by omega)
    have gap : 4 * ((T : ℚ) / k) - 3 ≤ 1 / k := by
      apply le_of_mul_le_mul_right _ pk
      rw [sub_mul, mul_assoc 4, div_mul_cancel₀ _ pk.ne', div_mul_cancel₀ _ pk.ne']
      linarith only [small]
    have right := le_max_right (2 * (1 - ((T : ℚ) / k) / u)) (5 * (u - (T : ℚ) / k) / 2)
    linarith only [gap, right, au]

/-- At u = 4/5 both formulas agree. The products include u = 0 and T = 0. -/
theorem branches (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (C : Fractional H V ω u) :
    (u ≤ 4 / 5 → (4 * u + 2) * T ≤ (5 * (k : ℚ) + 1) * u) ∧
    (4 / 5 ≤ u → 13 * (T : ℚ) ≤ (6 + 5 * u) * k + 2) := by
  obtain ⟨hk, tk⟩ := C.range un hr
  have pk : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  by_cases t : 0 < T
  · obtain ⟨A, L, μ, w, D⟩ := select_frame C un hr tk t
    have pu := D.pos_u C t
    let a := (T : ℚ) / k
    have ak : a * k = T := div_mul_cancel₀ _ pk.ne'
    have mesh := div_mul_cancel₀ (1 : ℚ) pk.ne'
    have au : a ≤ u := (div_le_iff₀ pk).mpr (by rw [mul_comm]; exact D.product C)
    have res : 0 ≤ 1 - a / u := sub_nonneg.mpr ((div_le_iff₀ pu).mpr (by rwa [one_mul]))
    have eq : u * (1 - a / u) = u - a := by rw [mul_sub, mul_one, mul_div_cancel₀ _ pu.ne']
    have h : 4 * a - 3 ≤ max (2 * (1 - a / u)) (5 * (u - a) / 2) + 1 / k :=
      bound hp hr un C
    constructor
    · intro l
      have q := mul_le_mul_of_nonneg_right l res
      rw [max_eq_left (by linarith only [q, eq] : 5 * (u - a) / 2 ≤ 2 * (1 - a / u))] at h
      have b : (4 * u + 2) * a ≤ 5 * u + u * (1 / (k : ℚ)) := by
        linarith only [mul_le_mul_of_nonneg_left h pu.le, eq]
      have g := mul_le_mul_of_nonneg_right b pk.le
      rw [mul_assoc, ak, add_mul (5 * u), mul_assoc u, mesh] at g
      linarith only [g]
    · intro l
      have q := mul_le_mul_of_nonneg_right l res
      rw [max_eq_right (by linarith only [q, eq] : 2 * (1 - a / u) ≤ 5 * (u - a) / 2)] at h
      have b : 13 * a ≤ 6 + 5 * u + 2 * (1 / (k : ℚ)) := by linarith only [h]
      have g := mul_le_mul_of_nonneg_right b pk.le
      rw [mul_assoc, ak, add_mul, mul_assoc 2, mesh] at g
      linarith only [g]
  · obtain ⟨F, hf, _⟩ := hr ∅ (by simp)
    have nn := C.nonneg_u hf
    rw [show T = 0 by omega, Nat.cast_zero, mul_zero, mul_zero]
    constructor
    · intro _
      exact mul_nonneg (by linarith only [pk]) nn
    · intro _
      have q := mul_nonneg (by linarith only [nn] : 0 ≤ 6 + 5 * u) pk.le
      linarith only [q]

#print axioms bound
#print axioms branches
end CoverWeights.Chord
