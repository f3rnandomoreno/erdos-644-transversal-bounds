import ExteriorReader

open Finset Cobertura
namespace ExteriorPressure
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
    {A W G Y : Finset α} {T t k e p n a b : ℕ}

/-- Remove Z and shrink the support at the same time. Only the part
of Z outside Y is charged in the first alternative. No anchor is required. -/
theorem discounted (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (ny : Y.card ≤ n) (Z : Finset α)
    (rt : Z.card ≤ T) (room : T + Z.card ≤ k)
    {h : ℕ} (spacing : k + T < n + 2 * e + (Z \ Y).card + h)
    (one : 3 * k + 3 * n + 11 * e + 3 * (Z \ Y).card + 2 * h < 11 * T)
    (two : k + 4 * n + 11 * e + 4 * (Z \ Y).card + Z.card + 3 * h ≤ 11 * T) :
    ∃ F ∈ H, Disjoint F Z ∧ e < (F \ Y).card := by
  let K := {F | F ∈ H ∧ Disjoint F Z}
  have sub : K ⊆ H := fun _ h => h.1
  have ht : Resiste K (T - Z.card + 1) := residual hr le_rfl rt
  by_contra no
  have esc : ∀ F ∈ K, (F \ (Y \ Z)).card ≤ e := by
    intro F hf
    have same : F \ (Y \ Z) = F \ Y := by
      ext x
      by_cases xf : x ∈ F
      · have nz : x ∉ Z := disjoint_left.mp hf.2 xf
        simp [xf, nz]
      · simp [xf]
    rw [same]
    exact le_of_not_gt (fun g => no ⟨F, hf.1, hf.2, g⟩)
  obtain ⟨A, ha, _⟩ := ht ∅ (by simp)
  have f := card_sdiff_add_card_inter Y Z
  have g := card_sdiff_add_card_inter Z Y
  rw [inter_comm Z Y] at g
  have sy : (Y \ Z).card ≤ n - (Y ∩ Z).card := by omega
  have := budgets hp hr un (by omega) sub ht (by omega) (by omega) esc sy (sub ha) (esc A ha)
    (h := h) (by omega)
  omega

/-- Inside any support of size at most k+T+c, one may veto up to k-T-c
points and still force an escaping row as soon as 3c < 2λ. The case
of zero slack uses the separate two-unit boundary allowance. -/
theorem internal (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    {c : ℕ} (ny : Y.card ≤ k + T + c) (margin : 3 * k + 2 ≤ 4 * T)
    (small : 6 * k + 3 * c < 8 * T) {Z : Finset α} (zy : Z ⊆ Y)
    (cost : Z.card + T + c ≤ k) :
    ∃ F ∈ H, Disjoint F Z ∧ 0 < (F \ Y).card := by
  have d : (Z \ Y).card = 0 := by rw [sdiff_eq_empty_iff_subset.mpr zy, card_empty]
  by_cases h : c = 0
  · exact discounted hp hr un ny Z (by omega) (by omega) (h := 1)
      (by omega) (by omega) (by omega)
  · exact discounted hp hr un ny Z (by omega) (by omega) (h := 0)
      (by omega) (by omega) (by omega)

/-- Stronger than a single escape. Retain the same interior budget
and find at least one reply with e+1 or more points outside Y. -/
theorem internal_width (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    {c : ℕ} (ny : Y.card ≤ k + T + c) (margin : 3 * k + 2 ≤ 4 * T)
    (small : 6 * k + 3 * c + 11 * e < 8 * T) {Z : Finset α} (zy : Z ⊆ Y)
    (cost : Z.card + T + c ≤ k) :
    ∃ F ∈ H, Disjoint F Z ∧ e < (F \ Y).card := by
  have d : (Z \ Y).card = 0 := by rw [sdiff_eq_empty_iff_subset.mpr zy, card_empty]
  by_cases h : e = 0
  · subst e
    exact internal hp hr un ny margin (by omega) zy cost
  · exact discounted hp hr un ny Z (by omega) (by omega) (h := 0)
      (by omega) (by omega) (by omega)

/-- Application at 30n. This uses only the rank, the resistance and
the existence of the small exceptional transversal inside the support.
The form or number of exceptional rows is immaterial. -/
theorem rank_thirty {m : ℕ} (large : 12 ≤ m) (hp : P7 H)
    (hr : Resiste H (23 * m - 1 + 1)) (un : ∀ F ∈ H, F.card = 30 * m)
    (ny : Y.card ≤ 54 * m) {Z : Finset α} (zy : Z ⊆ Y) (cost : Z.card ≤ 6 * m) :
    ∃ F ∈ H, Disjoint F Z ∧ 0 < (F \ Y).card :=
  internal hp hr un (c := m + 1) (by omega) (by omega) (by omega) zy (by omega)

#print axioms discounted
#print axioms internal
#print axioms internal_width
#print axioms rank_thirty
end ExteriorPressure
