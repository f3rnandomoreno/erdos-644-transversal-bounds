import ChordBound

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J : Finset α} {k T w : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

/-- Lower bound on fractional cover mass above one at a target ratio. -/
def threshold (y : ℚ) : ℚ := min (2 * y / (5 - 4 * y)) ((13 * y - 6) / 5)

theorem left {y : ℚ} (lo : 3 / 4 ≤ y) (hi : y ≤ 10 / 13) :
    threshold y = 2 * y / (5 - 4 * y) := by
  apply min_eq_left
  apply (div_le_iff₀ (by linarith only [hi] : 0 < 5 - 4 * y)).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem right {y : ℚ} (lo : 10 / 13 ≤ y) (hi : y ≤ 11 / 13) :
    threshold y = (13 * y - 6) / 5 := by
  apply min_eq_right
  apply (le_div_iff₀ (by linarith only [hi] : 0 < 5 - 4 * y)).mpr
  have a : 3 / 4 ≤ y := by linarith only [lo]
  linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr lo)]

theorem limit_value : 1 + threshold (11 / 13) = 2 := by
  rw [right (by norm_num) le_rfl]
  norm_num

/-- Uniform modulus. The numerator may be any target within delta of T/k
from above. No upper bound on the mass of the proposed cover is needed. -/
theorem modulus (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (inside : ∀ F ∈ H, F ⊆ V) (nonneg : ∀ x ∈ V, 0 ≤ ω x)
    (covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x) {y δ : ℚ} (hi : y ≤ 11 / 13)
    (ya : y ≤ (T : ℚ) / k + δ) (hd : 1 / (k : ℚ) ≤ δ) :
    1 + threshold y ≤ (∑ x ∈ V, ω x) + 4 * δ := by
  let W := ∑ x ∈ V, ω x
  let v := W - 1
  have dn := (div_nonneg (by norm_num : (0 : ℚ) ≤ 1) (Nat.cast_nonneg k)).trans hd
  have eq : W = 1 + v := by unfold v; ring
  change _ ≤ W + 4 * δ
  by_cases small : W ≤ 2
  · have C : Fractional H V ω v := ⟨inside, nonneg, covers, eq, by linarith only [eq, small]⟩
    obtain ⟨A, ha, _⟩ := hr ∅ (by simp)
    have vn := C.nonneg_u ha
    obtain ⟨hk, _⟩ := C.range un hr
    have pk : (0 : ℚ) < k := Nat.cast_pos.mpr hk
    have ak := div_mul_cancel₀ (T : ℚ) pk.ne'
    have mesh := div_mul_cancel₀ (1 : ℚ) pk.ne'
    obtain ⟨l, r⟩ := branches hp hr un C
    have step : threshold y ≤ v + 4 * δ := by
      rcases le_total v (4 / 5) with low | high
      · apply min_le_of_left_le
        apply (div_le_iff₀ (by linarith only [hi] : 0 < 5 - 4 * y)).mpr
        have q : (4 * v + 2) * ((T : ℚ) / k) ≤ 5 * v + v * (1 / (k : ℚ)) := by
          apply le_of_mul_le_mul_right _ pk
          rw [mul_assoc, ak, add_mul (5 * v), mul_assoc v, mesh]
          linarith only [l low]
        linarith only [q, ya, mul_le_mul_of_nonneg_left ya vn, mul_le_mul_of_nonneg_left hd vn,
          mul_le_mul_of_nonneg_right low dn, mul_le_mul_of_nonneg_right hi dn, dn]
      · apply min_le_of_right_le
        have q : 13 * ((T : ℚ) / k) ≤ 6 + 5 * v + 2 * (1 / (k : ℚ)) := by
          apply le_of_mul_le_mul_right _ pk
          rw [mul_assoc, ak, add_mul, mul_assoc 2, mesh]
          linarith only [r high]
        linarith only [q, ya, hd, dn]
    linarith only [eq, step]
  · have r : threshold y ≤ (13 * y - 6) / 5 := min_le_right ..
    linarith only [r, hi, dn, small]

/-- A finite corollary when T+1 is the chosen lower bound on tau. -/
theorem finite (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (inside : ∀ F ∈ H, F ⊆ V) (nonneg : ∀ x ∈ V, 0 ≤ ω x)
    (covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x)
    (hi : ((T : ℚ) + 1) / k ≤ 11 / 13) :
    1 + threshold (((T : ℚ) + 1) / k) ≤ (∑ x ∈ V, ω x) + 4 / k := by
  have m := modulus hp hr un inside nonneg covers hi (le_of_eq (add_div ..)) le_rfl
  simpa only [← mul_div_assoc, mul_one] using m

#print axioms left
#print axioms right
#print axioms limit_value
#print axioms modulus
#print axioms finite
end CoverWeights.Chord
