import DualHeavy

open Finset
namespace FractionalDual
variable {ι α : Type*} [Fintype ι] [DecidableEq α]
variable {F : ι → Finset α} {m k : ℚ}

/-- The primal packing estimate on the positive support. The numerator and
denominator are integers, but all inequalities are over the rationals. -/
theorem packing_pos [Nonempty ι] (T : Tests F m) (rank : ∀ i, ((F i).card : ℚ) ≤ k)
    (bound : k ≤ 4*m) (β : ι → ℚ) (pos : ∀ i, 0 < β i)
    (cap : ∀ a : α, (∑ i, β i * inc F i a) ≤ 1) :
    125*m*(∑ i, β i) < 124*k := by
  let W := ∑ i, β i
  have hw : 0 < W := sum_pos (fun i _ => pos i) univ_nonempty
  have mass : (∑ i, β i * W⁻¹) = 1 := by
    rw [← sum_mul]
    exact mul_inv_cancel₀ hw.ne'
  let M : Law ι := ⟨fun i => β i * W⁻¹, fun i => mul_pos (pos i) (inv_pos.mpr hw), mass⟩
  obtain ⟨i,hi⟩ := M.heavy T (fun j => (rank j).trans bound)
  rw [M.avg_two] at hi
  have p : ∀ a, M.prob F a * W ≤ 1 := by
    intro a
    unfold Law.prob Law.avg
    rw [sum_mul]
    apply le_trans _ (cap a)
    apply sum_le_sum
    intro j _
    change β j * W⁻¹ * inc F j a * W ≤ _
    have h := congrArg (fun z : ℚ => β j * inc F j a * z) (inv_mul_cancel₀ hw.ne')
    linarith only [h]
  have z : (∑ a ∈ F i, M.prob F a)*W ≤ ((F i).card : ℚ) := by
    rw [sum_mul]
    have r := sum_le_sum (s := F i) (fun a _ => p a)
    simpa using r
  change 125*m*W < 124*k
  linarith only [z,rank i,mul_lt_mul_of_pos_right hi hw]

omit [Fintype ι] in
theorem Tests.reindex {κ : Type*} (T : Tests F m) (f : κ → ι) :
    Tests (fun i => F (f i)) m :=
  ⟨T.pos, fun i j l => T.tri (f i) (f j) (f l),
    fun i j h l => T.four (f i) (f j) (f h) (f l),
    fun i j h l => T.refined (f i) (f j) (f h) (f l)⟩

/-- Rational fractional packing upper bound, without a positivity condition
on the individual weights, or a size bound on the ground set. -/
theorem packing (T : Tests F m) (rank : ∀ i, ((F i).card : ℚ) ≤ k)
    (hk : 0 < k) (bound : k ≤ 4*m) (β : ι → ℚ) (nn : ∀ i, 0 ≤ β i)
    (cap : ∀ a : α, (∑ i, β i * inc F i a) ≤ 1) :
    125*m*(∑ i, β i) < 124*k := by
  classical
  let S := univ.filter (fun i => 0 < β i)
  have ss : ∀ f : ι → ℚ, (∑ i : S, β i.val * f i.val) = ∑ i, β i * f i := by
    intro f
    change (∑ i ∈ S.attach, β i.val * f i.val) = _
    rw [sum_attach S (fun i => β i * f i)]
    apply sum_subset (subset_univ _)
    intro i hi h
    have z : β i = 0 := le_antisymm (le_of_not_gt (fun b => h (mem_filter.mpr ⟨hi,b⟩))) (nn i)
    rw [z,zero_mul]
  have total : (∑ i : S, β i.val) = ∑ i, β i := by simpa using ss (fun _ => 1)
  by_cases h : S.Nonempty
  · obtain ⟨i,hi⟩ := h
    let _ : Nonempty S := ⟨⟨i,hi⟩⟩
    rw [← total]
    apply packing_pos (T.reindex (fun i : S => i.val)) (fun i => rank i.val) bound
      (fun i => β i.val) (fun i => (mem_filter.mp i.property).2)
    intro a
    exact (ss (fun j => inc F j a)).trans_le (cap a)
  have empty : S = ∅ := not_nonempty_iff_eq_empty.mp h
  have z : ∑ i, β i = 0 := by
    apply sum_eq_zero
    intro i hi
    have ne : i ∉ S := by rw [empty]; simp
    exact le_antisymm (le_of_not_gt (fun b => ne (mem_filter.mpr ⟨hi,b⟩))) (nn i)
  rw [z,mul_zero]
  linarith only [hk]

#print axioms packing
end FractionalDual
