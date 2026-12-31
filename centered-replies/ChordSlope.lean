import ChordOrder

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J : Finset α} {k T w : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

/-- A cut of least deficiencies is supported by its last slope. The comparison
set need not be nested in the cut. In particular it can be the anchor trace
of a row attaining the maximum exterior size. -/
theorem supporting {d : α → ℚ} {t : ℚ} (sub : J ⊆ A)
    (lo : ∀ i ∈ I, d i ≤ t) (hi : ∀ i ∈ A \ I, t ≤ d i) :
    (∑ i ∈ I, d i) ≤ (∑ j ∈ J, d j) + ((I.card : ℚ) - J.card) * t := by
  let f := fun i => t - d i
  have good : ∑ i ∈ J ∩ I, f i ≤ ∑ i ∈ I, f i :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun i a _ => sub_nonneg.mpr (lo i a))
  have bad : ∑ i ∈ J \ I, f i ≤ 0 := by
    refine sum_nonpos fun i a => sub_nonpos.mpr (hi i ?_)
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp a).1, (mem_sdiff.mp a).2⟩
  have rel := sum_sdiff (f := f) (show J ∩ I ⊆ J from inter_subset_left ..)
  rw [sdiff_inter_self_left] at rel
  have bound : ∑ i ∈ J, f i ≤ ∑ i ∈ I, f i := by linarith only [good, bad, rel]
  unfold f at bound
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at bound
  linarith only [bound]

omit [DecidableEq α] in
theorem slope_lower {d : α → ℚ} {t : ℚ}
    (lo : ∀ i ∈ I, t ≤ d i) : (I.card : ℚ) * t ≤ ∑ i ∈ I, d i := by
  simpa only [sum_const, nsmul_eq_mul] using
    sum_le_sum (s := I) (f := fun _ => t) (g := d) lo

/-- Finite chord comparison. The point count discrepancy is at most T times
rho. If the slope is at most S/T, compare with the first trace J. For larger
slopes compare with the entire anchor, whose deficiency is at most S. -/
theorem chord {d : α → ℚ} {S ρ : ℚ}
    (sub : I ⊆ A) (first : J ⊆ A) (second : F ⊆ A \ I)
    (nn : ∀ i ∈ A, 0 ≤ d i) (order : ∀ i ∈ I, ∀ j ∈ A \ I, d i ≤ d j)
    (total : ∑ i ∈ A, d i ≤ S) (rn : 0 ≤ ρ) (rh : ρ ≤ 1)
    (width : (I.card : ℚ) - J.card - F.card ≤ T * ρ)
    (span : (T : ℚ) * (1 - ρ) ≤ (A.card : ℚ) - I.card + F.card) :
    (∑ i ∈ I, d i) - (∑ i ∈ F, d i) ≤ (∑ i ∈ J, d i) + S * ρ := by
  obtain ⟨t, tn, lo, hi⟩ := cutoff sub nn order
  have sf := slope_lower (d := d) (I := F) (t := t) fun i a => hi i (second a)
  by_cases small : (T : ℚ) * t ≤ S
  · have cut := supporting first lo hi
    have mass := mul_le_mul_of_nonneg_right small rn
    have size := mul_le_mul_of_nonneg_right width tn
    linarith only [sf, cut, mass, size]
  · have rest := slope_lower hi
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at rest
    have sj : 0 ≤ ∑ i ∈ J, d i := sum_nonneg fun i a => nn i (first a)
    have money := mul_le_mul_of_nonneg_right (le_of_not_ge small) (sub_nonneg.mpr rh)
    have count := mul_le_mul_of_nonneg_right span tn
    have eq := sum_sdiff (f := d) sub
    linarith only [sf, rest, sj, money, count, eq, total]

#print axioms supporting
#print axioms chord
end CoverWeights.Chord
