import ThresholdSix

/- Simultaneous tightness at mass two. Directed by Fernando Moreno Ruiz.
OpenAI Codex R9. No assumption on the sign of M - 2 in the cover itself. -/

open Finset Cobertura Seis Presion
namespace CoverWeights.Common

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V X Y A F S : Finset α} {k T n : ℕ} {M δ : ℚ} {ω : α → ℚ}
    {R : Lista α}

structure Bill (H : Set (Finset α)) (V : Finset α) (ω : α → ℚ) (M : ℚ) : Prop where
  inside : ∀ F ∈ H, F ⊆ V
  nonneg : ∀ x ∈ V, 0 ≤ ω x
  covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x
  total : ∑ x ∈ V, ω x = M

def ZeroList (H : Set (Finset α)) (R : Lista α) : Prop :=
  (∀ i, R i ∈ H) ∧ ∀ x, (occ R x).card ≤ 3

theorem of_empty (ok : Corta H R) (qzero : (quad R).card = 0) : ZeroList H R := by
  refine ⟨ok.1, fun x => ?_⟩
  have hh : x ∉ quad R := by simp [card_eq_zero.mp qzero]
  rw [es_quad] at hh
  have := ok.2 x
  omega

omit [DecidableEq α] in
theorem Bill.increasing (C : Bill H V ω M) (xy : X ⊆ Y) (yv : Y ⊆ V) :
    ∑ x ∈ X, ω x ≤ ∑ x ∈ Y, ω x :=
  sum_le_sum_of_subset_of_nonneg xy (fun i hi _ => C.nonneg i (yv hi))

theorem Bill.outside (C : Bill H V ω M) (hf : F ∈ H) (xv : X ⊆ V)
    (miss : Disjoint F X) : 1 + (∑ x ∈ X, ω x) ≤ M := by
  have le := C.increasing (show F ∪ X ⊆ V from union_subset (C.inside _ hf) xv) (Subset.refl V)
  rw [sum_union miss, C.total] at le
  linarith only [C.covers _ hf, le]

theorem incidence_three (all : ∀ i, R i ⊆ V) (cap : ∀ x, (occ R x).card ≤ 3) (C : Bill H V ω M) :
    (∑ i : Idx, ∑ x ∈ R i, ω x) + (∑ x ∈ V \ triples R, ω x) ≤ 3 * M := by
  have inc (i : Idx) : V.filter (fun x => x ∈ R i) = R i := by
    ext x
    exact mem_filter.trans ⟨And.right, fun a => ⟨all i a, a⟩⟩
  have eq : ∑ x ∈ V, ((occ R x).card : ℚ) * ω x =
      ∑ i : Idx, ∑ x ∈ R i, ω x := by
    simp_rw [occ, card_filter, Nat.cast_sum, sum_mul]
    rw [sum_comm]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      ← sum_filter, inc]
  have upper (x : α) (hx : x ∈ V) :
      ((occ R x).card : ℚ) * ω x + (if x ∉ triples R then ω x else 0) ≤ 3 * ω x := by
    have := cap x
    by_cases h : x ∈ triples R
    · rw [ite_eq_right (not_not.mpr h), es_triple.mp h]
      norm_num
    · rw [ite_eq_left h]
      rw [es_triple] at h
      have bb := mul_le_mul_of_nonneg_right
        (show ((occ R x).card : ℚ) ≤ 2 by
          exact_mod_cast (show (occ R x).card ≤ 2 by omega)) (C.nonneg x hx)
      linarith only [bb]
  have high := sum_le_sum upper
  have sub : V.filter (fun x => x ∉ triples R) = V \ triples R := by
    ext
    simp
  rw [sum_add_distrib, eq, ← mul_sum, ← sum_filter, sub, C.total] at high
  exact high

theorem ZeroList.three (z : ZeroList H R) (C : Bill H V ω M) :
    (∑ i : Idx, ∑ x ∈ R i, ω x) + (∑ x ∈ V \ triples R, ω x) ≤ 3 * M := incidence_three (fun i => C.inside _ (z.1 i)) z.2 C

theorem ZeroList.loss (z : ZeroList H R) (C : Bill H V ω (2+δ)) :
    (∑ x ∈ V \ triples R, ω x) ≤ 3 * δ := by
  have low := sum_le_sum (s := (univ : Finset Idx)) (fun i _ => C.covers _ (z.1 i))
  rw [sum_const, nsmul_eq_mul, seis] at low
  push_cast at low
  linarith only [low, z.three C]

theorem ZeroList.row (z : ZeroList H R) (C : Bill H V ω (2+δ)) (i : Idx) :
    (∑ x ∈ R i, ω x) + (∑ x ∈ V \ triples R, ω x) ≤ 1 + 3 * δ := by
  let f (j : Idx) := ∑ x ∈ R j, ω x
  have low := sum_le_sum (s := (univ.erase i)) (fun j _ => C.covers _ (z.1 j))
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), seis] at low
  have restore := sum_erase_add univ f (mem_univ i)
  unfold f at restore
  norm_num at low
  linarith only [low, restore, z.three C]

#print axioms incidence_three
#print axioms of_empty
#print axioms ZeroList.three
#print axioms ZeroList.loss
#print axioms ZeroList.row
end CoverWeights.Common
