import ChordParameters

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J : Finset α} {k T w : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

/-- A veto in the anchor and in L. The complementary part of L has exactly
the size of I. -/
theorem reply (D : Frame H k T V ω A L μ w)
    (hr : Resiste H (T + 1)) (ia : I ⊆ A) (it : I.card ≤ T) :
    ∃ F ∈ H, F ∩ A ⊆ A \ I ∧ (F ∩ L).card ≤ I.card ∧ I.card ≤ (A \ F).card := by
  obtain ⟨J, jl, cj⟩ := exists_subset_card_eq (s := L) (n := T - I.card)
    (by rw [D.count]; omega)
  obtain ⟨F, hf, miss⟩ := hr (I ∪ J) (by have := card_union_le I J; omega)
  obtain ⟨fi, fj⟩ := disjoint_union_right.mp miss
  have iv : I ⊆ A \ F := by
    intro x hx
    exact mem_sdiff.mpr ⟨ia hx, fun xf => disjoint_left.mp fi xf hx⟩
  have fl : F ∩ L ⊆ L \ J := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
      fun xj => disjoint_left.mp fj (mem_inter.mp hx).1 xj⟩
  have fa : F ∩ A ⊆ A \ I := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
      fun xi => disjoint_left.mp fi (mem_inter.mp hx).1 xi⟩
  have h := card_le_card fl
  rw [card_sdiff_of_subset jl, D.count, cj] at h
  exact ⟨F, hf, fa, by omega, card_le_card iv⟩

/-- No additional losses outside the cut can exceed their point count. -/
theorem missing {d : α → ℚ} (hi : ∀ i ∈ A, d i ≤ 1) (ia : I ⊆ A) (fa : F ⊆ A \ I) :
    (∑ i ∈ A, d i) ≤ (∑ i ∈ I, d i) + (∑ i ∈ F, d i) +
      ((A.card : ℚ) - I.card - F.card) := by
  have h := mass_le (ω := d) (A := (A \ I) \ F) (μ := 1)
    (fun x hx => hi x (mem_sdiff.mp (mem_sdiff.mp hx).1).1)
  rw [card_sdiff_of_subset fa, Nat.cast_sub (card_le_card fa), card_sdiff_of_subset ia,
    Nat.cast_sub (card_le_card ia)] at h
  linarith only [h, sum_sdiff (f := d) ia, sum_sdiff (f := d) fa]

/-- At the discrete threshold the veto fits. The last two inequalities
are the width and span hypotheses of the chord comparison. -/
theorem capacities {S E Z ρ B j f : ℚ}
    (rk : 3 * k + 2 ≤ 4 * T) (small : S + E ≤ k / 4) (en : 0 ≤ E)
    (zn : 0 ≤ Z) (upper : 2 * B ≤ k + E / 2 - Z + S + 1)
    (bound : (w : ℚ) ≤ S + E) (first : (k : ℚ) ≤ j + T + w)
    (second : (k : ℚ) ≤ f + B + w)
    (width : (T : ℚ) - k + 3 * (S + E) + 1 ≤ T * ρ) :
    B ≤ T ∧ B - j - f ≤ T * ρ ∧ (T : ℚ) * (1 - ρ) ≤ (k : ℚ) - B + f := by
  have rk' : 3 * (k : ℚ) + 2 ≤ 4 * T := by exact_mod_cast rk
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [en, zn, upper, bound, first, second, width, rk', small,
    Nat.cast_nonneg (α := ℚ) k, Nat.cast_nonneg (α := ℚ) w]

/-- Combine the losses after the two traces have been compared. -/
theorem defects {S E Z B l m p c c₀ c₁ c₂ : ℚ}
    (wn : (w : ℚ) ≤ S + E)
    (low : (k : ℚ) + E / 2 - Z - 1 ≤ 2 * B - c)
    (high : 2 * B - c ≤ k + E / 2 - Z + 1)
    (balance : m = l + p) (ib : B ≤ m) (li : l ≤ B)
    (cap : c₀ ≤ S) (pay : p + c₁ ≤ c₀ + E)
    (miss : c₀ ≤ c + c₁ + (m - B))
    (endpt : c₂ ≤ S + E - w) (compare : c - c₁ ≤ c₂ + 2 * Z) :
    (k : ℚ) + p - 2 * m ≤ E / 2 + Z + 2 * (S + E - w) + 1 ∧
    2 * m - k - p - w ≤ E / 2 + Z + 2 * (S + E - w) + 1 := by
  constructor <;> linarith only [wn, low, high, balance, ib, li, cap, pay, miss, endpt, compare]

#print axioms capacities
#print axioms defects
end CoverWeights.Chord
