import WeightPick

open Finset Cobertura
namespace CoverWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
  {V A L I F : Finset α} {k T w B : ℕ} {u μ : ℚ} {ω : α → ℚ}

namespace Frame
variable (D : Frame H k T V ω A L μ w) (C : Fractional H V ω u)
include D

theorem core_card : (A ∪ L).card = k + T := by
  rw [card_union_of_disjoint D.separated, D.size, D.count]

theorem row_card (sz : F.card = k) :
    (F ∩ A).card + (F ∩ L).card + (F \ (A ∪ L)).card = k := by
  have hh : Disjoint (F ∩ A) (F ∩ L) :=
    D.separated.mono (inter_subset_right ..) (inter_subset_right ..)
  rw [← card_union_of_disjoint hh, ← inter_union_distrib_left, card_inter_add_card_sdiff, sz]

theorem lost (sz : F.card = k) :
    (A \ F).card = (F ∩ L).card + (F \ (A ∪ L)).card := by
  have h := card_sdiff_add_card_inter A F
  rw [inter_comm, D.size] at h
  have := D.row_card sz
  omega

include C

theorem anchor_cap : 1 ≤ (k : ℚ) * μ := by
  have h := mass_le (A := A) (ω := ω) (μ := μ)
    (fun x hx => D.low x (mem_sdiff.mpr ⟨C.inside A D.anchor hx,
      fun xl => disjoint_left.mp D.separated hx xl⟩))
  rw [D.size] at h
  exact (C.covers A D.anchor).trans h

theorem veto_cap : (T : ℚ) * μ ≤ u := by
  have lb := sum_le_sum (s := L) (f := fun _ => μ) (g := ω) D.high
  rw [sum_const, nsmul_eq_mul, D.count] at lb
  have ub := mass_mono C (union_subset (C.inside A D.anchor) D.veto) (Subset.refl V)
  rw [sum_union D.separated, C.total] at ub
  linarith only [ub, lb, C.covers A D.anchor]

theorem pos_mu : 0 < μ := by
  by_contra! h
  have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k : (0 : ℚ) ≤ k) h
  linarith only [this, D.anchor_cap C]

theorem pos_u (t : 0 < T) : 0 < u :=
  (mul_pos (Nat.cast_pos.mpr t) (D.pos_mu C)).trans_le (D.veto_cap C)

theorem product : (T : ℚ) ≤ k * u := by
  have h := mul_le_mul_of_nonneg_left (D.anchor_cap C) (Nat.cast_nonneg T)
  have g := mul_le_mul_of_nonneg_left (D.veto_cap C) (Nat.cast_nonneg k)
  linarith only [h, g]

/-- The anchor surplus is retained. It pays for a proportionally heavy first veto. -/
theorem row_mass (hf : F ∈ H) :
    (∑ x ∈ A, ω x) ≤ (∑ x ∈ F ∩ A, ω x) +
      ((F ∩ L).card : ℚ) * μ + u - T * μ := by
  have hh : Disjoint (F ∩ A) (F ∩ L) :=
    D.separated.mono (inter_subset_right ..) (inter_subset_right ..)
  have eq := sum_sdiff (f := ω) (show F ∩ (A ∪ L) ⊆ F from inter_subset_left ..)
  rw [sdiff_inter_self_left, inter_union_distrib_left, sum_union hh] at eq
  have total := sum_sdiff (f := ω) (union_subset (C.inside A D.anchor) D.veto)
  rw [sum_union D.separated, C.total] at total
  have outer : F \ (A ∪ L) ⊆ V \ (A ∪ L) := by
    intro x hx
    obtain ⟨xf, ny⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨C.inside F hf xf, ny⟩
  have out := mass_mono C outer (sdiff_subset ..)
  have excess := sum_le_sum_of_subset_of_nonneg (f := fun x => ω x - μ)
    (show F ∩ L ⊆ L from inter_subset_right ..) (fun i hi _ => sub_nonneg.mpr (D.high i hi))
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    D.count] at excess
  linarith only [eq, total, out, excess, C.covers F hf]

theorem exterior_cap (un : ∀ F ∈ H, F.card = k) :
    (w : ℚ) * μ ≤ k * μ - 1 + (u - T * μ) := by
  obtain ⟨F, hf, hw⟩ := D.tight
  have h := mass_le (A := F ∩ A) (ω := ω) (μ := μ) (fun x hx =>
    D.low x (mem_sdiff.mpr ⟨C.inside F hf (mem_inter.mp hx).1,
      fun xl => disjoint_left.mp D.separated (mem_inter.mp hx).2 xl⟩))
  have g := D.row_card (un F hf)
  rw [hw] at g
  have gc := congrArg (fun n : ℕ => (n : ℚ) * μ) g
  simp only [Nat.cast_add] at gc
  linarith only [gc, h, D.row_mass C hf, C.covers A D.anchor]

/-- Product form of w ≤ k - T/u. It requires no division and covers u = 1. -/
theorem exterior_product (un : ∀ F ∈ H, F.card = k) :
    (w : ℚ) * u + T ≤ k * u := by
  have g := mul_le_mul_of_nonneg_right (D.exterior_cap C un)
    (C.nonneg_u D.anchor)
  have h := mul_le_mul_of_nonneg_left (D.veto_cap C) (sub_nonneg.mpr C.small)
  apply le_of_mul_le_mul_right _ (D.pos_mu C)
  linarith only [g, h]

end Frame
#print axioms Frame.exterior_product

end CoverWeights
