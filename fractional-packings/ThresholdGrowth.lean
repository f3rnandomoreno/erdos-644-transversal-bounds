import ThresholdChain

/- A small fractional cover forces large fourfold minima after a bounded
number of deletions. Fernando Moreno Ruiz, R9. OpenAI Codex. -/

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J G Z : Finset α} {k T w B : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

open Seis
variable {n b : ℕ}

theorem growth (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (room : n * b ≤ T) (rank : k ≤ 2 * (T - n * b))
    (no : ∀ Z : Finset α, Chain H n Z → Z.card ≤ n * b → False) :
    ∃ j < n, ∃ Z : Finset α, Chain H j Z ∧ Z.card ≤ j * b ∧
      ∃ R : Lista α, Minima {F | F ∈ H ∧ Disjoint F Z} R ∧ b < (quad R).card := by
  by_contra fail
  have build (i : ℕ) (hin : i ≤ n) : ∃ Z : Finset α, Chain H i Z ∧ Z.card ≤ i * b := by
    induction i with
    | zero => exact ⟨∅, Chain.start, by simp⟩
    | succ i ih =>
      obtain ⟨Z,ch,sz⟩ := ih (by omega)
      have fit := sz.trans (Nat.mul_le_mul_right b (show i ≤ n by omega))
      let K := {F | F ∈ H ∧ Disjoint F Z}
      have rk : Resiste K (T - Z.card + 1) := by
        intro W hw
        obtain ⟨F, hf, d⟩ := hr (W ∪ Z) (by have := card_union_le W Z; omega)
        exact ⟨F, ⟨hf, (disjoint_union_right.mp d).2⟩, (disjoint_union_right.mp d).1⟩
      obtain ⟨R,mn⟩ := Seis.existe rk (fun F f => un F f.1) (by omega)
      have small : (quad R).card ≤ b := by
        by_contra! greater
        exact fail ⟨i,hin,Z,ch,sz,R,mn,greater⟩
      refine ⟨Z ∪ quad R,Chain.step ch mn.1,?_⟩
      rw [Nat.succ_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add sz small)
  obtain ⟨Z,ch,sz⟩ := build n le_rfl
  exact no Z ch sz

theorem positive_minimum (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (room : n * b ≤ T) (rank : k ≤ 2 * (T - n * b))
    (inside : ∀ F ∈ H, F ⊆ V) (nonneg : ∀ x ∈ V, 0 ≤ ω x)
    (covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x) {y δ : ℚ} (hi : y ≤ 11 / 13)
    (ya : y ≤ ((T - n*b : ℕ) : ℚ) / k + δ) (hd : 1 / (k : ℚ) ≤ δ)
    (saving : 1 - threshold y + 4 * δ < 4^n * (2 - ∑ x ∈ V, ω x)) :
    ∃ j < n, ∃ Z : Finset α, Chain H j Z ∧ Z.card ≤ j * b ∧
      ∃ R : Lista α, Minima {F | F ∈ H ∧ Disjoint F Z} R ∧ b < (quad R).card := by
  refine growth hr un room rank ?_
  intro Z ch sz
  have q : y ≤ ((T - Z.card : ℕ) : ℚ) / k + δ :=
    ya.trans (add_le_add_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left sz T))
        (Nat.cast_nonneg k)) _)
  exact saving.not_ge (chain_price hp hr un ch (sz.trans room) inside nonneg covers hi q hd)

#print axioms growth
#print axioms positive_minimum
end CoverWeights.Chord
