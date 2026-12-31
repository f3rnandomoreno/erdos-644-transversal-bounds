import ChordBound

/- Derived from the ChordCenter proof of Fernando Moreno Ruiz (SDBNNF).
OpenAI Codex R9. The balancing drift is reduced on the high-mass branch. -/

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J : Finset α} {k T w : ℕ} {u μ s e : ℚ} {ω : α → ℚ}


def tilt (u : ℚ) : ℚ := 7 * (5 * u - 4) / 10

theorem tilt_range (hu : 4 / 5 ≤ u) (us : u ≤ 1) : 0 ≤ tilt u ∧ tilt u ≤ 1 := by
  unfold tilt
  constructor <;> linarith only [hu, us]

theorem tilted_width {a : ℚ} (P : Parameters a u s e) (ak : a * k = T)
    (rank : 3 * k + 2 ≤ 4 * T) :
    (T : ℚ) - k + 3 * k * (s + e) + 1 ≤ T * tilt u := by
  have rank' : 3 * (k : ℚ) + 2 ≤ 4 * T := by exact_mod_cast rank
  have pos := P.positive
  have r := mul_le_mul_of_nonneg_right P.reserve (Nat.cast_nonneg k)
  rw [sub_mul, one_mul, div_mul_eq_mul_div, ak] at r
  have a1 : (11 : ℚ) / 3 ≤ tilt u + 3 / u := by
    apply le_of_mul_le_mul_right _ pos
    rw [add_mul, div_mul_cancel₀ _ pos.ne']
    unfold tilt
    linarith only [sq_nonneg (105 * u - 97)]
  have a2 := mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg T)
  have id : (T : ℚ) * (3 / u) = 3 * (T / u : ℚ) := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (T : ℚ) 3]
  rw [mul_add, id] at a2
  linarith only [rank', r, a2]

/- All estimates are in units of points. S, E and Z below are respectively
k times s, e and the balancing correction. No assumption on six-row minima. -/
set_option maxHeartbeats 1500000 in
theorem shifted (D : Frame H k T V ω A L μ w) (C : Fractional H V ω u)
    (un : ∀ F ∈ H, F.card = k) (hr : Resiste H (T + 1))
    (hu : 4 / 5 ≤ u) (rk : 3 * k + 2 ≤ 4 * T) (hk : 0 < k)
    (hs : s * (k * μ) = k * μ - 1) (he : e * (k * μ) = u - T * μ)
    (hw : (w : ℚ) ≤ k * (s + e)) (P : Parameters ((T : ℚ) / k) u s e) :
    ∃ F ∈ H, ∃ η : ℕ, 0 < w + η ∧
      k + (F \ (A ∪ L)).card ≤ 2 * (A \ F).card + η ∧
      2 * (A \ F).card ≤ k + (F \ (A ∪ L)).card + w + η ∧
      2 * (w : ℚ) + η ≤ k * (2 * (s + e) + (e + s * tilt u) / 2) + 1 := by
  let d := loss ω μ
  let S : ℚ := k * s
  let E : ℚ := k * e
  let Z : ℚ := S * tilt u / 2
  obtain ⟨rn, rh⟩ := tilt_range hu P.small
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
  have width : (T : ℚ) - k + 3 * (S + E) + 1 ≤ T * tilt u := by
    have c := tilted_width P (div_mul_cancel₀ _ pk.ne') rk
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

theorem tilt_price (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (D : Frame H k T V ω A L μ w) (C : Fractional H V ω u)
    (hu : 4 / 5 ≤ u) (rk : 3 * k + 2 ≤ 4 * T)
    (hs : s * (k * μ) = k * μ - 1) (he : e * (k * μ) = u - T * μ)
    (hw : (w : ℚ) ≤ k * (s + e)) (P : Parameters ((T : ℚ) / k) u s e) :
    4 * (T : ℚ) - 3 * k - 1 ≤ 5 * (k * u - T) / 2 - 3 * (5 * u - 4) * (k * s) / 20 := by
  obtain ⟨hk, tk⟩ := C.range un hr
  have pk : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  obtain ⟨F, hf, η, pos, a, b, cost⟩ := shifted D C un hr hu rk hk hs he hw P
  have pay := tolerant_of_P7 hp hr un tk D.anchor subset_union_left D.core_card
    D.exterior hf a b pos
  have cast : 4 * (T : ℚ) ≤ 3 * k + 2 * w + η := by exact_mod_cast pay
  have eq := P.mass
  rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ P.positive.ne'] at eq
  have id := congrArg (· * (k : ℚ)) eq
  simp only [sub_mul, mul_assoc, div_mul_cancel₀ _ pk.ne'] at id
  unfold tilt at cost
  linarith only [cast, cost, id]

#print axioms tilt_price
end CoverWeights.Chord
