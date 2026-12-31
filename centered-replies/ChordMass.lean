import ChordSlope

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J : Finset α} {k T w : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

/-- Deficiency at the threshold. Only values on A are used. -/
def loss (ω : α → ℚ) (μ : ℚ) (i : α) : ℚ := 1 - ω i / μ

omit [DecidableEq α] in
theorem loss_sum (ω : α → ℚ) (μ : ℚ) (hm : 0 < μ) (I : Finset α) :
    (∑ i ∈ I, loss ω μ i) * μ = I.card * μ - ∑ i ∈ I, ω i := by
  rw [sum_mul]
  have term : ∀ i ∈ I, loss ω μ i * μ = μ - ω i := by
    intro i _
    rw [loss, sub_mul, one_mul, div_mul_cancel₀ _ hm.ne']
  rw [sum_congr rfl term, sum_sub_distrib, sum_const, nsmul_eq_mul]

variable (D : Frame H k T V ω A L μ w) (C : Fractional H V ω u)
include D C

theorem range : (∀ i ∈ A, 0 ≤ loss ω μ i) ∧ (∀ i ∈ A, loss ω μ i ≤ 1) := by
  have pm := D.pos_mu C
  constructor
  · intro i ai
    apply sub_nonneg.mpr
    apply (div_le_iff₀ pm).mpr
    rw [one_mul]
    exact D.low i (mem_sdiff.mpr ⟨C.inside A D.anchor ai,
      fun il => disjoint_left.mp D.separated ai il⟩)
  · intro i ai
    exact sub_le_self _ (div_nonneg (C.nonneg i (C.inside A D.anchor ai)) pm.le)

theorem loss_anchor (hs : s * (k * μ) = k * μ - 1) :
    ∑ i ∈ A, loss ω μ i ≤ k * s := by
  apply le_of_mul_le_mul_right _ (D.pos_mu C)
  rw [loss_sum _ _ (D.pos_mu C), D.size]
  linarith only [hs, C.covers A D.anchor]

/-- Every row pays simultaneously for its exterior and the deficiencies in
its trace on A. The extremal row gives the low end of the chord. -/
theorem loss_price (he : e * (k * μ) = u - T * μ) (hf : F ∈ H) (size : F.card = k) :
    ((F \ (A ∪ L)).card : ℚ) + (∑ i ∈ F ∩ A, loss ω μ i) ≤
      (∑ i ∈ A, loss ω μ i) + k * e := by
  have g := congrArg (fun n : ℕ => (n : ℚ) * μ) (D.row_card size)
  simp only [Nat.cast_add] at g
  apply le_of_mul_le_mul_right _ (D.pos_mu C)
  rw [add_mul, add_mul, loss_sum _ _ (D.pos_mu C), loss_sum _ _ (D.pos_mu C), D.size]
  linarith only [g, he, D.row_mass C hf]

/-- This selects the comparison trace J. Its size is at least k - T - w.
This is the discrete substitute for the endpoint estimate C(g) ≤ R. -/
theorem endpoint (un : ∀ F ∈ H, F.card = k)
    (hs : s * (k * μ) = k * μ - 1) (he : e * (k * μ) = u - T * μ) :
    ∃ J ⊆ A, k ≤ J.card + T + w ∧
      ∑ i ∈ J, loss ω μ i ≤ k * (s + e) - w := by
  obtain ⟨G, hg, out⟩ := D.tight
  have maxL : (G ∩ L).card ≤ T := by
    rw [← D.count]
    exact card_le_card inter_subset_right
  have count := D.row_card (un G hg)
  have pay := loss_price D C he hg (un G hg)
  rw [out] at pay
  exact ⟨G ∩ A, inter_subset_right, by omega, by linarith only [pay, loss_anchor D C hs]⟩

#print axioms loss_price
#print axioms endpoint
end CoverWeights.Chord
