import WeightExterior

open Finset Cobertura
namespace CoverWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
  {V A L I F : Finset α} {k T w B : ℕ} {u μ : ℚ} {ω : α → ℚ}

namespace Frame
variable (D : Frame H k T V ω A L μ w) (C : Fractional H V ω u)
include D C

/-- A veto with B heaviest anchor points controls the number returning from L.
The final inequality retains the threshold μ without any rounding. -/
theorem first_reply (hr : Resiste H (T + 1)) (tk : T ≤ k) (bt : B ≤ T) :
    ∃ F ∈ H, B ≤ (A \ F).card ∧ (F ∩ L).card ≤ B ∧
      (B : ℚ) ≤ k * (((F ∩ L).card : ℚ) * μ + u - T * μ) := by
  obtain ⟨I, ia, ci, best⟩ := heaviest (A := A) (B := B) ω (by rw [D.size]; omega)
  obtain ⟨J, jl, cj⟩ := exists_subset_card_eq (s := L) (n := T - B) (by rw [D.count]; omega)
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
  refine ⟨F, hf, ci ▸ card_le_card iv, ?_, ?_⟩
  · have h := card_le_card fl
    rw [card_sdiff_of_subset jl, D.count, cj] at h
    omega
  · have g := heaviest_remainder ia best
    rw [D.size, ci] at g
    have cap := mass_mono C fa ((show A \ I ⊆ A from sdiff_subset).trans
      (C.inside A D.anchor))
    have cap' := mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg k)
    have h := mul_le_mul_of_nonneg_left (D.row_mass C hf) (Nat.cast_nonneg k)
    have lb := mul_le_mul_of_nonneg_left (C.covers A D.anchor) (Nat.cast_nonneg B)
    linarith only [g, cap', h, lb]

/-- Unnormalised version of ζ ≤ b s + e. -/
theorem deficit {s e : ℚ}
    (hs : s * (k * μ) = k * μ - 1) (he : e * (k * μ) = u - T * μ)
    (bound : (B : ℚ) ≤ k * (((F ∩ L).card : ℚ) * μ + u - T * μ)) :
    (B : ℚ) - (F ∩ L).card ≤ B * s + k * e := by
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1)
    (D.anchor_cap C))
  have g := congrArg (fun z : ℚ => B * z) hs
  have h := congrArg (fun z : ℚ => k * z) he
  linarith only [g, h, bound]

end Frame

/-- The toleranced first-reply inequality with no extra points outside A ∪ L. -/
def Tolerant (H : Set (Finset α)) (k T : ℕ) : Prop :=
  ∀ {A Y F : Finset α} {w η : ℕ}, A ∈ H → A ⊆ Y → Y.card = k + T →
    (∀ G ∈ H, (G \ Y).card ≤ w) → F ∈ H →
    k + (F \ Y).card ≤ 2 * (A \ F).card + η →
    2 * (A \ F).card ≤ k + (F \ Y).card + w + η →
    0 < w + η → 4 * T ≤ 3 * k + 2 * w + η

#print axioms Frame.first_reply
#print axioms Frame.deficit

end CoverWeights
