import WeightSharpen

open Finset Cobertura
namespace CoverWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
  {V A L I F : Finset α} {k T w B : ℕ} {u μ : ℚ} {ω : α → ℚ}
/-- Transfer the refined finite inequality to a nearby target ratio. -/
theorem refined_modulus {a y δ : ℚ} (yn : 3 / 4 ≤ y) (hi : y ≤ 5 / 6)
    (au : a ≤ 1) (us : u ≤ 1) (short : y ≤ a + δ) (nn : 0 ≤ δ)
    (fin : refined a (y - 3 / 4 - 5 * δ / 4) ≤ u) :
    refined y (y - 3 / 4) ≤ u + 4 * δ := by
  let t := y - 3 / 4
  let x := t - 5 * δ / 4
  have tp : 0 ≤ t := sub_nonneg.mpr yn
  have th : t ≤ 1 / 12 := by unfold t; linarith only [hi]
  have dp : 0 < 90 - 152 * t := by linarith only [th]
  have xp : 0 < 90 - 152 * x := by unfold x; linarith only [th, nn]
  change min (a * (90 + 8 * x) / (90 - 152 * x)) (a + 8 * x / 5) ≤ u at fin
  change min (y * (90 + 8 * t) / (90 - 152 * t)) (y + 8 * t / 5) ≤ _
  rcases min_le_iff.mp fin with l | r
  · have g := (div_le_iff₀ xp).mp l
    unfold x at g
    apply min_le_of_left_le
    apply (div_le_iff₀ dp).mpr
    have d := mul_le_mul_of_nonneg_right short (by linarith only [tp] : 0 ≤ 90 + 8 * t)
    linarith only [d, g, mul_le_mul_of_nonneg_right au nn, mul_le_mul_of_nonneg_right us nn,
      mul_le_mul_of_nonneg_right th nn, nn]
  · unfold x at r
    exact min_le_of_right_le (by linarith only [r, short, nn])

theorem tangent_bound (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (inside : ∀ F ∈ H, F ⊆ V) (nonneg : ∀ x ∈ V, 0 ≤ ω x)
    (covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x) {y δ : ℚ} (yn : 3 / 4 ≤ y) (hi : y ≤ 5 / 6)
    (ya : y ≤ (T : ℚ) / k + δ) (hd : 1 / (k : ℚ) ≤ δ) (near : δ ≤ y - 3 / 4) :
    1 + refined y (y - 3 / 4) ≤ (∑ x ∈ V, ω x) + 4 * δ := by
  let W := ∑ x ∈ V, ω x
  have dn := (div_nonneg (by norm_num : (0 : ℚ) ≤ 1) (Nat.cast_nonneg k)).trans hd
  by_cases small : W ≤ 2
  · have C : Fractional H V ω (W - 1) :=
      ⟨inside, nonneg, covers, by unfold W; ring, by linarith only [small]⟩
    obtain ⟨hk, tk⟩ := C.range un hr
    have pk : (0 : ℚ) < k := Nat.cast_pos.mpr hk
    have low : 3 / 4 ≤ (T : ℚ) / k := by linarith only [ya, near]
    have r := (le_div_iff₀ pk).mp low
    have rank : 3 * k ≤ 4 * T := by
      exact_mod_cast (show 3 * (k : ℚ) ≤ 4 * T by linarith only [r])
    have ax : (T : ℚ) / k ≤ 1 := (div_le_iff₀ pk).mpr (by rw [one_mul]; exact_mod_cast tk)
    obtain ⟨s, e, P, h⟩ := first_loss hp hr un C rank
    have xt : y - 3 / 4 - 5 * δ / 4 ≤ 1 / 4 := by linarith only [hi, dn]
    have test : 4 * (y - 3 / 4 - 5 * δ / 4) ≤ 2 * (s + e) + (s + 2 * e) / (4 - s) :=
      by linarith only [ya, hd, h]
    have g := refined_modulus yn hi ax C.small ya dn (refined_ratio P xt test)
    change _ ≤ W + 4 * δ
    linarith only [g]
  · have h : refined y (y - 3 / 4) ≤ y + 8 * (y - 3 / 4) / 5 := min_le_right ..
    change _ ≤ W + 4 * δ
    linarith only [h, hi, dn, small]

end CoverWeights

namespace CoverWeights

/-- Rational epsilon form of the refined bound. No optimization hypothesis on
the covers is needed. The ambient type may be infinite and the finite
ground sets may vary with n. -/
theorem eventual_refined {α : Type*} [DecidableEq α] {H : ℕ → Set (Finset α)}
    {V : ℕ → Finset α} {k T : ℕ → ℕ} {ω : ℕ → α → ℚ} {y : ℚ}
    (hp : ∀ n, P7 (H n)) (hr : ∀ n, Resiste (H n) (T n + 1))
    (un : ∀ n, ∀ F ∈ H n, F.card = k n)
    (inside : ∀ n, ∀ F ∈ H n, F ⊆ V n)
    (nonneg : ∀ n, ∀ x ∈ V n, 0 ≤ ω n x)
    (covers : ∀ n, ∀ F ∈ H n, 1 ≤ ∑ x ∈ F, ω n x)
    (yn : 3 / 4 < y) (hi : y ≤ 5 / 6)
    (lower : ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, y ≤ ((T n : ℚ) + 1) / k n + ε)
    (mesh : ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, 1 / (k n : ℚ) ≤ ε) :
    ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N,
      1 + refined y (y - 3 / 4) ≤ (∑ x ∈ V n, ω n x) + ε := by
  intro ε pos
  let q := min (ε / 8) ((y - 3 / 4) / 2)
  have sm : 0 < q := lt_min (by linarith only [pos]) (by linarith only [yn])
  have qε : q ≤ ε / 8 := min_le_left ..
  have qy : q ≤ (y - 3 / 4) / 2 := min_le_right ..
  obtain ⟨N, hl⟩ := lower q sm
  obtain ⟨M, hm⟩ := mesh q sm
  refine ⟨max N M, ?_⟩
  intro n hn
  have l := hl n (by omega)
  rw [add_div] at l
  have h := hm n (by omega)
  have shortfall : y ≤ (T n : ℚ) / k n + 2 * q := by linarith only [l, h]
  have step : 1 / (k n : ℚ) ≤ 2 * q := by linarith only [h, sm]
  have near : 2 * q ≤ y - 3 / 4 := by linarith only [qy]
  have g := tangent_bound (hp n) (hr n) (un n) (inside n) (nonneg n) (covers n)
    yn.le hi shortfall step near
  linarith only [g, qε]

#print axioms tangent_bound
#print axioms eventual_refined

end CoverWeights
