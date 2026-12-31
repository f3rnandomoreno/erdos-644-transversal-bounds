import WeightVeto

open Finset Cobertura
namespace CoverWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
  {V A L I F : Finset α} {k T w B : ℕ} {u μ : ℚ} {ω : α → ℚ}

/-- All scale-free identities needed for the two-variable optimisation. -/
structure Parameters (a u s e : ℚ) : Prop where
  positive : 0 < u
  small : u ≤ 1
  rank : 3 / 4 ≤ a
  zeroS : 0 ≤ s
  zeroE : 0 ≤ e
  mass : e = u * (1 - a / u - s)
  reserve : s + e ≤ 1 - a / u
  quarter : 1 - a / u ≤ 1 / 4

namespace Frame
variable (D : Frame H k T V ω A L μ w) (C : Fractional H V ω u)
include D C

theorem parameters (un : ∀ F ∈ H, F.card = k) (rank : 3 * k ≤ 4 * T) (hk : 0 < k) :
    ∃ s e : ℚ, s * (k * μ) = k * μ - 1 ∧ e * (k * μ) = u - T * μ ∧
      (w : ℚ) ≤ k * (s + e) ∧ Parameters ((T : ℚ) / k) u s e := by
  let s := 1 - 1 / (k * μ)
  let e := (u - T * μ) / (k * μ)
  let a := (T : ℚ) / k
  have cap := D.anchor_cap C
  have pos : 0 < k * μ := by linarith only [cap]
  have pk : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have pu := D.pos_u C (by omega)
  have hs : s * (k * μ) = k * μ - 1 := by
    unfold s
    rw [sub_mul, one_mul, div_mul_cancel₀ _ pos.ne']
  have he : e * (k * μ) = u - T * μ := div_mul_cancel₀ _ pos.ne'
  have sn : 0 ≤ s := by
    apply le_of_mul_le_mul_right _ pos
    rw [zero_mul, hs]
    linarith only [cap]
  have en : 0 ≤ e := div_nonneg (sub_nonneg.mpr (D.veto_cap C)) pos.le
  have ar : 3 / 4 ≤ a := by
    have rr : 3 * (k : ℚ) ≤ 4 * T := by exact_mod_cast rank
    apply (le_div_iff₀ pk).mpr
    linarith only [rr]
  have mass : e = u * (1 - a / u - s) := by
    have af : a * (k * μ) = T * μ := by
      unfold a
      rw [← mul_assoc, div_mul_cancel₀ _ pk.ne']
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ pu.ne']
    apply mul_right_cancel₀ pos.ne'
    rw [sub_mul, sub_mul, mul_assoc u s, hs, he, af]
    ring
  have rs : 0 ≤ 1 - a / u - s := by
    apply le_of_mul_le_mul_left _ pu
    rw [mul_zero, ← mass]
    exact en
  have reserve : s + e ≤ 1 - a / u := by
    have h := mul_le_mul_of_nonneg_right C.small rs
    linarith only [h, mass]
  have quarter : 1 - a / u ≤ 1 / 4 := by
    have h : 3 / 4 ≤ a / u := by
      apply (le_div_iff₀ pu).mpr
      linarith only [ar, C.small]
    linarith only [h]
  refine ⟨s, e, hs, he, ?_, pu, C.small, ar, sn, en, mass, reserve, quarter⟩
  apply le_of_mul_le_mul_right _ (D.pos_mu C)
  calc
    (w : ℚ) * μ ≤ k * μ - 1 + (u - T * μ) := D.exterior_cap C un
    _ = k * (s + e) * μ := by rw [← hs, ← he]; ring

end Frame
#print axioms Frame.parameters

end CoverWeights
