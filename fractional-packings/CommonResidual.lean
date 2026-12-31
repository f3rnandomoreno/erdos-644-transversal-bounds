import CommonSeparation
import CommonFive

/- A test on every list in the residual, without bounding the maximum
degree. R9, Fernando Moreno Ruiz and OpenAI Codex. -/

open Finset Cobertura Seis Presion
namespace CoverWeights.Common

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V X Y A F S : Finset α} {k T n : ℕ} {M δ : ℚ} {ω : α → ℚ}
    {R : Lista α}

variable {μ : ℚ}

theorem Head.six (D : Head V X ω μ) (C : Bill H V ω M)
    (rows : ∀ i, R i ∈ H) (miss : ∀ i, Disjoint (R i) X) :
    6 + 3 * (∑ x ∈ X, ω x) ≤ 3*M + excess R * μ := by
  have sub (j : Idx) : R j ⊆ V \ X := fun _ hx =>
    mem_sdiff.mpr ⟨C.inside _ (rows j) hx,disjoint_left.mp (miss j) hx⟩
  have low := sum_le_sum (s := (univ : Finset Idx)) (fun i _ => C.covers _ (rows i))
  rw [sum_const, nsmul_eq_mul, seis] at low
  push_cast at low
  linarith only [low, D.budget C sub]

theorem Head.strict (D : Head V X ω μ) (C : Bill H V ω M)
    (rows : ∀ i, R i ∈ H) (miss : ∀ i, Disjoint (R i) X)
    (saving : M < 2 ∨ (M ≤ 2 ∧ X.card * μ < ∑ x ∈ X, ω x)) :
    3 * X.card < excess R := by
  by_contra! no
  have le : (excess R : ℚ) ≤ 3 * X.card := by exact_mod_cast no
  have bill := D.six C rows miss
  rcases saving with gap | ⟨h,lt⟩
  · linarith only [D.payment, gap, bill, mul_le_mul_of_nonneg_right le D.nonneg]
  · linarith only [h, lt, bill, mul_le_mul_of_nonneg_right le D.nonneg]

theorem Head.high (D : Head V X ω μ) (C : Bill H V ω M)
    (rows : ∀ i, R i ∈ H) (miss : ∀ i, Disjoint (R i) X) (small : M ≤ 2) :
    3 * X.card ≤ excess R := by
  have positive : 0 < μ := by
    have low := C.covers _ (rows 0)
    have cap := mass_le (A := R 0) (ω := ω) (μ := μ) (fun x hx =>
      D.upper x (mem_sdiff.mpr ⟨C.inside _ (rows 0) hx,disjoint_left.mp (miss 0) hx⟩))
    by_contra! no
    linarith only [low,cap,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (R 0).card) no]
  by_contra! no
  have le : (excess R : ℚ) < 3 * X.card := by exact_mod_cast no
  linarith only [D.six C rows miss,small,D.payment,mul_lt_mul_of_pos_right le positive]

theorem excess_quad (cap : Corta H R) : excess R = (quad R).card := by
  unfold excess quad
  rw [card_filter]
  refine sum_congr rfl ?_
  intro x _
  have := cap.2 x
  split <;> omega

theorem Head.minimum (D : Head V X ω μ) (C : Bill H V ω M)
    (ok : Corta {F | F ∈ H ∧ Disjoint F X} R) (small : M ≤ 2) :
    3 * X.card ≤ (quad R).card := by
  rw [← excess_quad ok]
  exact D.high C (fun i => (ok.1 i).1) (fun i => (ok.1 i).2) small

#print axioms Head.six
#print axioms Head.strict
#print axioms Head.high
#print axioms excess_quad
#print axioms Head.minimum
end CoverWeights.Common
