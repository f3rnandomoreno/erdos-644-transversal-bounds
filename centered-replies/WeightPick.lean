import Pressure
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Cobertura
namespace CoverWeights

/-!
Rational fractional covers on a finite ground set.
Research directed by Fernando Moreno Ruiz.
-/
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
  {V A L I F : Finset α} {k T w B : ℕ} {u μ : ℚ} {ω : α → ℚ}

/-- The ambient type need not be finite. All rows lie in the designated ground set. -/
structure Fractional (H : Set (Finset α)) (V : Finset α) (ω : α → ℚ) (u : ℚ) : Prop where
  inside : ∀ F ∈ H, F ⊆ V
  nonneg : ∀ x ∈ V, 0 ≤ ω x
  covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x
  total : ∑ x ∈ V, ω x = 1 + u
  small : u ≤ 1

/-- Exchange one point to get a heaviest subset, including when its size is zero. -/
theorem heaviest (ω : α → ℚ) (h : B ≤ A.card) :
    ∃ I ⊆ A, I.card = B ∧ ∀ x ∈ A \ I, ∀ y ∈ I, ω x ≤ ω y := by
  obtain ⟨J, sub, cj⟩ := exists_subset_card_eq h
  obtain ⟨I, hi, best⟩ := exists_max_image (A.powersetCard B) (fun S => ∑ x ∈ S, ω x)
    ⟨J, mem_powersetCard.mpr ⟨sub, cj⟩⟩
  obtain ⟨si, ci⟩ := mem_powersetCard.mp hi
  refine ⟨I, si, ci, ?_⟩
  intro x hx y hy
  obtain ⟨xa, nx⟩ := mem_sdiff.mp hx
  have ne : x ∉ I.erase y := fun h' => nx (mem_of_mem_erase h')
  have sz : (insert x (I.erase y)).card = B := by
    have := card_pos.mpr (show I.Nonempty from ⟨y, hy⟩)
    rw [card_insert_of_notMem ne, card_erase_of_mem hy]
    omega
  have h' := best (insert x (I.erase y))
    (mem_powersetCard.mpr ⟨insert_subset xa ((erase_subset y I).trans si), sz⟩)
  rw [sum_insert ne] at h'
  linarith only [h', sum_erase_add I ω hy]

/-- The remaining mass is at most the proportional share after a heaviest veto. -/
theorem heaviest_remainder (si : I ⊆ A)
    (hi : ∀ x ∈ A \ I, ∀ y ∈ I, ω x ≤ ω y) :
    (A.card : ℚ) * (∑ x ∈ A \ I, ω x) ≤
      ((A.card : ℚ) - I.card) * (∑ x ∈ A, ω x) := by
  have h : ∀ x ∈ A \ I, (I.card : ℚ) * ω x ≤ ∑ y ∈ I, ω y := by
    intro x hx
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := I) (f := fun _ => ω x) (g := ω) (hi x hx))
  have g := sum_le_sum h
  rw [← mul_sum, sum_const, nsmul_eq_mul, card_sdiff_of_subset si,
    Nat.cast_sub (card_le_card si)] at g
  rw [← sum_sdiff (f := ω) si]
  linarith only [g]

omit [DecidableEq α] in
theorem mass_mono (cover : Fractional H V ω u) {D E : Finset α} (de : D ⊆ E) (ev : E ⊆ V) :
    ∑ x ∈ D, ω x ≤ ∑ x ∈ E, ω x :=
  sum_le_sum_of_subset_of_nonneg de fun i hi _ => cover.nonneg i (ev hi)

omit [DecidableEq α] in
theorem mass_le (bound : ∀ x ∈ A, ω x ≤ μ) :
    ∑ x ∈ A, ω x ≤ (A.card : ℚ) * μ := by
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := A) (f := ω) (g := fun _ => μ) bound)

omit [DecidableEq α] in
theorem Fractional.nonneg_u (cover : Fractional H V ω u) (ha : A ∈ H) : 0 ≤ u := by
  have h := mass_mono cover (cover.inside A ha) (Subset.refl V)
  rw [cover.total] at h
  linarith only [h, cover.covers A ha]

/-- Data selected by the top-weight veto. The bound w is attained by a row. -/
structure Frame (H : Set (Finset α)) (k T : ℕ) (V : Finset α) (ω : α → ℚ)
    (A L : Finset α) (μ : ℚ) (w : ℕ) : Prop where
  anchor : A ∈ H
  size : A.card = k
  veto : L ⊆ V
  count : L.card = T
  separated : Disjoint A L
  low : ∀ x ∈ V \ L, ω x ≤ μ
  high : ∀ x ∈ L, μ ≤ ω x
  exterior : ∀ F ∈ H, (F \ (A ∪ L)).card ≤ w
  tight : ∃ F ∈ H, (F \ (A ∪ L)).card = w

theorem select_frame (cover : Fractional H V ω u) (un : ∀ F ∈ H, F.card = k)
    (hr : Resiste H (T + 1)) (tk : T ≤ k) (t : 0 < T) :
    ∃ A L μ w, Frame H k T V ω A L μ w := by
  classical
  obtain ⟨D, hd, _⟩ := hr ∅ (by simp)
  have tv : T ≤ V.card := tk.trans ((un D hd) ▸ card_le_card (cover.inside D hd))
  obtain ⟨L, lv, cl, best⟩ := heaviest ω tv
  obtain ⟨y, hy, small⟩ := exists_min_image L ω (card_pos.mp (cl.symm ▸ t))
  obtain ⟨A, ha, miss⟩ := hr L (by omega)
  let rows := V.powerset.filter (fun F => F ∈ H)
  have mem : ∀ F ∈ H, F ∈ rows := fun F hf =>
    mem_filter.mpr ⟨mem_powerset.mpr (cover.inside F hf), hf⟩
  obtain ⟨G, hg, largest⟩ := exists_max_image rows (fun F => (F \ (A ∪ L)).card)
    ⟨A, mem A ha⟩
  exact ⟨A, L, ω y, (G \ (A ∪ L)).card, ha, un A ha, lv, cl, miss,
    fun x hx => best x hx y hy, small, fun F hf => largest F (mem F hf),
    G, (mem_filter.mp hg).2, rfl⟩

#print axioms select_frame
#print axioms heaviest_remainder

end CoverWeights
