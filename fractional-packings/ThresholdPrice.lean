import ThresholdEscape
import ThresholdBudget
import ThresholdTilt

/- Fernando Moreno Ruiz, R9. OpenAI Codex. Joint estimate for two vetoes.
No hypothesis about the minimum of any six-list is required. -/

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J G Z : Finset α} {k T w B : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

theorem reserve_join (D : Frame H k T V ω A L μ w) (C : Fractional H V ω u)
    (un : ∀ F ∈ H, F.card = k) (hf : F ∈ H) (hg : G ∈ H)
    (il : I ⊆ L) (fi : Disjoint F I) (gz : Disjoint G Z)
    (compare : 4 * (∑ x ∈ L \ Z, (ω x - μ)) ≤ 9 * (∑ x ∈ I, (ω x - μ)))
    (hs : s * (k * μ) = k * μ - 1) (he : e * (k * μ) = u - T * μ) :
    4 * ((G \ (A ∪ L ∪ F)).card : ℚ) ≤
      4 * k * s + 9 * (k * (s + e) - (F \ (A ∪ L)).card) := by
  have one := reserve_first D C un hf hg il fi
  have two := reserve_second D C un hg gz (A ∪ L ∪ F)
  have nn : 0 ≤ ∑ x ∈ G \ (A ∪ L ∪ F), ω x :=
    sum_nonneg (fun i hi => C.nonneg i (C.inside G hg (mem_sdiff.mp hi).1))
  apply le_of_mul_le_mul_right _ (D.pos_mu C)
  linarith only [one, two, nn, compare, hs, he]

set_option maxHeartbeats 1300000 in
theorem reserve_price (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (D : Frame H k T V ω A L μ w) (C : Fractional H V ω u)
    (hu : 4 / 5 ≤ u) (rk : 3 * k + 2 ≤ 4 * T)
    (hs : s * (k * μ) = k * μ - 1) (he : e * (k * μ) = u - T * μ)
    (hw : (w : ℚ) ≤ k * (s + e)) (P : Parameters ((T : ℚ) / k) u s e) :
    16 * (4 * (T : ℚ) - 3 * k - 1) + 1 ≤ 39 * (k * u - T) + (43 - 39 * u) * (k * s) := by
  obtain ⟨hk, tk⟩ := C.range un hr
  have pk : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have eq := P.mass
  rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ P.positive.ne'] at eq
  have id := congrArg (· * (k : ℚ)) eq
  simp only [sub_mul, mul_assoc, div_mul_cancel₀ _ pk.ne'] at id
  by_cases tight : 3 * k + 2 * w + 2 ≤ 4 * T
  · have rank : 13 * T ≤ 11 * k + 2 := by
      have old := (branches hp hr un C).2 hu
      have q := mul_le_mul_of_nonneg_right C.small pk.le
      exact_mod_cast (show 13 * (T : ℚ) ≤ 11 * k + 2 by linarith only [old, q])
    have bound := anchored_of_P7 hp hr un tk (by omega) D.anchor subset_union_left
      D.core_card D.exterior
    let B := (4 * T - 2 * k - 2 * w - 1) / 2
    let d := fun x => ω x - μ
    have cl := D.count
    obtain ⟨I, il, ci, hi⟩ := heaviest (A := L) (B := T - B) d (by omega)
    obtain ⟨Z, zl, cz, hz⟩ := heaviest (A := L) (B := k - T) d (by omega)
    have cmp := trim (by omega) il zl hi hz (fun i a => sub_nonneg.mpr (D.high i a))
      (by unfold B at ci; omega)
    obtain ⟨F, hf, fi, price⟩ := first_escape hp hr un D tk tight (B := B) rfl il ci
    obtain ⟨G, hg, gz, bill⟩ := further_escape hp hr un D rk F zl (by omega)
    have paid := reserve_join D C un hf hg il fi gz cmp hs he
    have p : 8 * (T : ℚ) ≤ 6 * k + 4 * w + 2 + (F \ (A ∪ L)).card := by exact_mod_cast price
    have q : 8 * (T : ℚ) ≤ 6 * k + 3 * (F \ (A ∪ L)).card +
        8 * (G \ (A ∪ L ∪ F)).card := by exact_mod_cast bill
    linarith only [p, q, paid, hw, id]
  · have low : 3 * (k : ℚ) + 2 ≤ 4 * T := by exact_mod_cast rk
    have high : 4 * (T : ℚ) ≤ 3 * k + 2 * w + 1 := by
      exact_mod_cast (show 4 * T ≤ 3 * k + 2 * w + 1 by omega)
    linarith only [low, high, id, hw, mul_nonneg pk.le P.zeroS]

#print axioms reserve_join
#print axioms reserve_price
end CoverWeights.Chord
