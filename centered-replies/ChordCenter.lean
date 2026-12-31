import ChordReply

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J : Finset α} {k T w : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

/- All estimates are in units of points. S, E and Z below are respectively
k times s, e and the balancing correction. No assumption on six-row minima. -/
set_option maxHeartbeats 1500000 in
theorem centered (D : Frame H k T V ω A L μ w) (C : Fractional H V ω u)
    (un : ∀ F ∈ H, F.card = k) (hr : Resiste H (T + 1))
    (rk : 3 * k + 2 ≤ 4 * T) (hk : 0 < k)
    (hs : s * (k * μ) = k * μ - 1) (he : e * (k * μ) = u - T * μ)
    (hw : (w : ℚ) ≤ k * (s + e)) (P : Parameters ((T : ℚ) / k) u s e) :
    ∃ F ∈ H, ∃ η : ℕ, 0 < w + η ∧
      k + (F \ (A ∪ L)).card ≤ 2 * (A \ F).card + η ∧
      2 * (A \ F).card ≤ k + (F \ (A ∪ L)).card + w + η ∧
      2 * (w : ℚ) + η ≤ k * (2 * (s + e) + (e + s * drift u) / 2) + 1 := by
  let d := loss ω μ
  let S : ℚ := k * s
  let E : ℚ := k * e
  let Z : ℚ := S * drift u / 2
  obtain ⟨rn, rh⟩ := drift_range P.small
  have pk : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have sn : 0 ≤ S := mul_nonneg pk.le P.zeroS
  have en : 0 ≤ E := mul_nonneg pk.le P.zeroE
  have zn : 0 ≤ Z := by unfold Z; exact div_nonneg (mul_nonneg sn rn) (by norm_num)
  have zh : 2 * Z ≤ S := by unfold Z; linarith only [mul_le_mul_of_nonneg_left rh sn]
  have small : S + E ≤ k / 4 := by
    unfold S E
    linarith only [mul_le_mul_of_nonneg_left (P.reserve.trans P.quarter) pk.le]
  have wn : (w : ℚ) ≤ S + E := by unfold S E; rw [← mul_add]; exact hw
  have total : ∑ i ∈ A, d i ≤ S := loss_anchor D C hs
  obtain ⟨nn, cap⟩ := range D C
  have full : (k : ℚ) + E / 2 - Z - 1 ≤ 2 * (A.card : ℚ) - ∑ i ∈ A, d i := by
    rw [D.size]
    linarith only [pk, total, small, en, zn]
  obtain ⟨I, ia, lo, hi, order⟩ :=
    first_cut (by linarith only [small, zh, en, pk]) nn full
  have isum : ∑ i ∈ I, d i ≤ S :=
    (sum_le_sum_of_subset_of_nonneg ia (fun i a _ => nn i a)).trans total
  have ib : 2 * (I.card : ℚ) ≤ k + E / 2 - Z + S + 1 := by
    change 2 * (I.card : ℚ) - (∑ i ∈ I, d i) ≤ _ at hi
    linarith only [hi, isum]
  have it : I.card ≤ T := by
    have rr : 3 * (k : ℚ) + 2 ≤ 4 * T := by exact_mod_cast rk
    exact_mod_cast (show (I.card : ℚ) ≤ T by linarith only [rr, ib, small, en, zn, pk])
  obtain ⟨F, hf, fa, fl, lost⟩ := reply D hr ia it
  obtain ⟨J, ja, jlo, jpay⟩ := endpoint D C un hs he
  have first : (k : ℚ) ≤ J.card + T + w := by exact_mod_cast jlo
  have second : (k : ℚ) ≤ (F ∩ A).card + (I.card : ℚ) + w := by
    have row := D.row_card (un F hf)
    have bound := D.exterior F hf
    exact_mod_cast (show k ≤ (F ∩ A).card + I.card + w by omega)
  have width : (T : ℚ) - k + 3 * (S + E) + 1 ≤ T * drift u := by
    have c := width_ineq P (div_mul_cancel₀ _ pk.ne') rk
    unfold S E
    linarith only [c]
  obtain ⟨_, left, right⟩ := capacities rk small en zn ib wn first second width
  rw [← D.size] at right
  have compare := chord ia ja fa nn order total rn rh left right
  have pay := loss_price D C he hf (un F hf)
  have miss := missing cap ia fa
  have shape : ((A \ F).card : ℚ) + (F ∩ A).card = A.card := by
    exact_mod_cast (by rw [inter_comm F A]; exact card_sdiff_add_card_inter A F :
      (A \ F).card + (F ∩ A).card = A.card)
  have miss' : (∑ i ∈ A, d i) ≤ (∑ i ∈ I, d i) + (∑ i ∈ F ∩ A, d i) +
      (((A \ F).card : ℚ) - I.card) := by
    unfold d
    linarith only [shape, miss]
  have bal : ((A \ F).card : ℚ) = (F ∩ L).card + ((F \ (A ∪ L)).card : ℚ) := by
    exact_mod_cast D.lost (un F hf)
  have cv : (I.card : ℚ) ≤ (A \ F).card := by exact_mod_cast lost
  have cl : ((F ∩ L).card : ℚ) ≤ I.card := by exact_mod_cast fl
  have endpt : ∑ i ∈ J, d i ≤ S + E - w := by
    unfold S E
    rw [← mul_add]
    exact jpay
  have cmp : (∑ i ∈ I, d i) - (∑ i ∈ F ∩ A, d i) ≤ (∑ i ∈ J, d i) + 2 * Z := by
    unfold Z
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℚ) ≠ 0)]
    exact compare
  obtain ⟨low, high⟩ := defects wn lo hi bal cv cl total pay miss' endpt cmp
  obtain ⟨η, pos, a, b, cost⟩ := whole_tolerance (by linarith only [en, zn, wn]) low high
  refine ⟨F, hf, η, pos, a, b, ?_⟩
  unfold Z S E at cost
  linarith only [cost]

#print axioms centered
end CoverWeights.Chord
