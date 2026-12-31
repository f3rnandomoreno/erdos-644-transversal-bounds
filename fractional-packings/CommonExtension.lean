import CommonCharge

/- The heaviest points of a disjoint response extend any prescribed
veto below budget. R9, Fernando Moreno Ruiz and OpenAI Codex. -/

open Finset Cobertura Seis Presion
namespace CoverWeights.Common

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V X Y A F S : Finset α} {k T n : ℕ} {M δ : ℚ} {ω : α → ℚ}
    {R : Lista α}

theorem Bill.extend (C : Bill H V ω M) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (tk : T ≤ k) (xv : X ⊆ V) (size : X.card ≤ T) :
    (T : ℚ) - X.card ≤ k * (M - 1 - ∑ x ∈ X, ω x) := by
  obtain ⟨A, ha, ax⟩ := hr X (by omega)
  have sizeA := un A ha
  obtain ⟨I, ia, ci, best⟩ := heaviest (A := A) (B := T - X.card) ω (by omega)
  have wt := heaviest_remainder ia best
  have two := sum_sdiff (f := ω) ia
  have ic : (I.card : ℚ) = T - (X.card : ℚ) := by
    rw [ci, Nat.cast_sub size]
  rw [sizeA, ic] at wt
  have ny := card_union_le X I
  obtain ⟨G, hg, gy⟩ := hr (X ∪ I) (by omega)
  have bill := C.outside hg (union_subset xv (ia.trans (C.inside A ha))) gy
  rw [sum_union (ax.symm.mono_right ia)] at bill
  have p := mul_le_mul_of_nonneg_left (C.covers A ha)
      (show 0 ≤ (T : ℚ) - X.card from sub_nonneg.mpr (Nat.cast_le.mpr size))
  have kn : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  linarith only [wt, p, mul_le_mul_of_nonneg_left bill kn, congrArg (fun z : ℚ => k*z) two]

theorem Bill.cost (C : Bill H V ω M) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (tk : T ≤ k) (xv : X ⊆ V)
    {e : ℚ} (nn : 0 ≤ e) (light : M - 1 - ∑ x ∈ X, ω x ≤ e) :
    (T : ℚ) ≤ X.card + k * e := by
  have kn : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  by_cases size : X.card ≤ T
  · linarith only [C.extend hr un tk xv size, mul_le_mul_of_nonneg_left light kn]
  · have le : (T : ℚ) ≤ X.card := Nat.cast_le.mpr (by omega)
    exact le.trans (le_add_of_nonneg_right (mul_nonneg kn nn))

theorem Bill.trace (C : Bill H V ω (2+δ)) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (tk : T ≤ k) (nd : 0 ≤ δ)
    {e : ℚ} (cost : (∑ x ∈ V \ S, ω x) ≤ e) (hf : F ∈ H) :
    (T : ℚ) ≤ (F ∩ S).card + k * (δ + e) := by
  have pos := sum_nonneg (s := V \ S) (f := ω)
    (fun x hx => C.nonneg x (mem_sdiff.mp hx).1)
  apply C.cost hr un tk (inter_subset_left.trans (C.inside F hf)) (add_nonneg nd (pos.trans cost))
  have sub : F \ S ⊆ V \ S := sdiff_subset_sdiff (C.inside F hf) (Subset.refl S)
  have le := C.increasing sub sdiff_subset
  have eq := sum_sdiff (f := ω) (show F ∩ S ⊆ F from inter_subset_left)
  rw [sdiff_inter_self_left] at eq
  linarith only [eq, le, cost, C.covers F hf]

#print axioms Bill.extend
#print axioms Bill.cost
#print axioms Bill.trace
end CoverWeights.Common
