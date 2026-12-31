import AnchorCost
import WeightLimit

open Finset Cobertura
namespace CoverWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
  {V A L I F : Finset α} {k T w B : ℕ} {u μ : ℚ} {ω : α → ℚ}

/-- Covering weight at most two gives the auxiliary restrictions without any
appeal to P7. A veto on a row and one extra positive point costs k+1. -/
theorem Fractional.range (C : Fractional H V ω u) (un : ∀ F ∈ H, F.card = k)
    (hr : Resiste H (T + 1)) : 0 < k ∧ T ≤ k := by
  obtain ⟨A, ha, _⟩ := hr ∅ (by simp)
  have ex : ∀ F ∈ H, ∃ x ∈ F, 0 < ω x := by
    intro F hf
    by_contra! h
    linarith only [mass_le h, C.covers F hf]
  obtain ⟨x, hx, _⟩ := ex A ha
  have ca := un A ha
  refine ⟨by rw [← ca]; exact card_pos.mpr ⟨x, hx⟩, ?_⟩
  by_contra! tk
  obtain ⟨B, hb, ba⟩ := hr A (by omega)
  obtain ⟨y, hy, pos⟩ := ex B hb
  have ya : y ∉ A := fun h => disjoint_left.mp ba hy h
  obtain ⟨F, hf, miss⟩ := hr (insert y A) (by rw [card_insert_of_notMem ya]; omega)
  have sub := insert_subset (C.inside B hb hy) (C.inside A ha)
  have upper := mass_mono C (union_subset (C.inside F hf) sub) (Subset.refl V)
  rw [sum_union miss, sum_insert ya, C.total] at upper
  linarith only [C.covers F hf, C.covers A ha, C.small, upper, pos]

theorem anchored_of_P7 (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (tk : T ≤ k) : Anchored H k T := by
  intro A Y w rank ha ay cy esc
  have h := AnchorCost.bound (t := 0) hp hr un rank tk ha ay cy esc
  omega

theorem tolerant_of_P7 (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (tk : T ≤ k) : Tolerant H k T := by
  intro A Y F w η ha ay cy esc hf lo hi pos
  by_contra! bad
  exact SharpCore.exclude (t := 0) (e := η) hp hr un tk ha ay cy esc hf
    (by omega) lo (by omega) pos

/-- Section 14 for an arbitrary rational fractional cover of total at most two. -/
theorem weight_bound (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (cover : Fractional H V ω u) :
    ((T : ℚ) + 1) ≤ ((11 * k + 10) * u + 5) / (8 * u + 5) := by
  have tk := (cover.range un hr).2
  exact weight_bound_of_anchored cover un hr tk (anchored_of_P7 hp hr un tk)

/-- An intermediate loss estimate with additive term 1/k. -/
theorem first_loss (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (cover : Fractional H V ω u) (rank : 3 * k ≤ 4 * T) :
    ∃ s e : ℚ, Parameters ((T : ℚ) / k) u s e ∧
      4 * ((T : ℚ) / k) - 3 ≤ 2 * (s + e) + (s + 2 * e) / (4 - s) + 1 / k := by
  obtain ⟨hk, tk⟩ := cover.range un hr
  exact finite_reduction cover un hr tk rank hk (tolerant_of_P7 hp hr un tk)

/-- An intermediate finite bound with explicit correction to x. -/
theorem first_loss_branches (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (cover : Fractional H V ω u) (rank : 3 * k ≤ 4 * T) :
    1 + branches ((T : ℚ) / k) ((T : ℚ) / k - 3 / 4 - 1 / k / 4) ≤ 1 + u := by
  obtain ⟨hk, tk⟩ := cover.range un hr
  exact finite_branches cover un hr tk rank hk (tolerant_of_P7 hp hr un tk)

/-- Uniform inequality for every rational cover, including total weight
above two. No growth assumption on k or lower bound on T is needed. -/
theorem first_loss_modulus (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (inside : ∀ F ∈ H, F ⊆ V) (nonneg : ∀ x ∈ V, 0 ≤ ω x)
    (covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x) {y δ : ℚ} (yn : y ≤ 5 / 6)
    (ya : y ≤ (T : ℚ) / k + δ) (hd : 1 / (k : ℚ) ≤ δ) :
    1 + branches y (y - 3 / 4) ≤ (∑ x ∈ V, ω x) + 4 * δ := by
  let W := ∑ x ∈ V, ω x
  by_cases small : W ≤ 2
  · have C : Fractional H V ω (W - 1) :=
      ⟨inside, nonneg, covers, by unfold W; ring, by linarith only [small]⟩
    obtain ⟨hk, tk⟩ := C.range un hr
    have h := modulus_reduction C un hr tk hk (tolerant_of_P7 hp hr un tk) yn ya hd
    change _ ≤ W + 4 * δ
    linarith only [h]
  · have h : branches y (y - 3 / 4) ≤ y + 8 * (y - 3 / 4) / 5 := min_le_right ..
    have dn := (div_nonneg (by norm_num : (0 : ℚ) ≤ 1) (Nat.cast_nonneg k)).trans hd
    change _ ≤ W + 4 * δ
    linarith only [h, yn, dn, small]

#print axioms weight_bound
#print axioms first_loss
#print axioms first_loss_branches
#print axioms first_loss_modulus

end CoverWeights
