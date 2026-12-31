import ThresholdPairs

/- A specialization of Bollobás's set-pairs inequality, with one common
bound s for the second family. Fernando Moreno Ruiz, R9. OpenAI Codex. -/

open Finset
namespace FractionalDual.Representative.Bollobas
variable {α β : Type*} [DecidableEq α] {U A B : Finset α} {s k : ℕ}

set_option maxHeartbeats 1300000 in
theorem inequality (I : Finset β) (P Q : β → Finset α)
    (au : ∀ i ∈ I, P i ⊆ U) (bu : ∀ i ∈ I, Q i ⊆ U)
    (small : ∀ i ∈ I, (Q i).card ≤ s)
    (dis : ∀ i ∈ I, Disjoint (P i) (Q i))
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (P i) (Q j)) :
    ∑ i ∈ I, fee s (P i).card ≤ 1 := by
  classical
  induction U using Finset.strongInductionOn generalizing I P with
  | _ U ih =>
    by_cases empty : I = ∅
    · simp [empty]
    by_cases zero : ∃ i ∈ I, (P i).card = 0
    · obtain ⟨i,hi,e⟩ := zero
      have singleton : I = {i} := by
        ext j
        rw [mem_singleton]
        refine ⟨fun h => ?_, by rintro rfl; exact hi⟩
        by_contra ne
        exact cross i hi j h (Ne.symm ne) (by simp [card_eq_zero.mp e])
      simp [singleton, e, fee]
    have pos (i : β) (hi : i ∈ I) : 0 < (P i).card :=
      Nat.pos_of_ne_zero (fun q => zero ⟨i,hi,q⟩)
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
    have big := (pos i hi).trans_le (card_le_card (au i hi))
    have step (x : α) (xu : x ∈ U) :
        (∑ j ∈ I, (if x ∉ Q j then fee s ((P j).erase x).card else 0)) ≤ 1 := by
      rw [← sum_filter]
      refine ih (U.erase x) (erase_ssubset xu) _ (fun j => (P j).erase x) ?_ ?_ ?_ ?_ ?_
      · intro j hj y hy
        exact mem_erase.mpr ⟨(mem_erase.mp hy).1,au j (mem_filter.mp hj).1 (mem_erase.mp hy).2⟩
      · intro j hj y hy
        obtain ⟨h,n⟩ := mem_filter.mp hj
        exact mem_erase.mpr ⟨fun eq => n (eq ▸ hy), bu j h hy⟩
      · intro j hj
        exact small j (mem_filter.mp hj).1
      · intro j hj
        exact (dis j (mem_filter.mp hj).1).mono_left (erase_subset _ _)
      · intro j hj l hl jl
        obtain ⟨y,yp,yq⟩ := not_disjoint_iff.mp
          (cross j (mem_filter.mp hj).1 l (mem_filter.mp hl).1 jl)
        exact not_disjoint_iff.mpr ⟨y,
          mem_erase.mpr ⟨fun eq => (mem_filter.mp hl).2 (eq ▸ yq), yp⟩,yq⟩
    have high := sum_le_sum step
    rw [sum_comm, sum_const, nsmul_eq_mul] at high
    have low := sum_le_sum (s := I) (fun j hj =>
      delete_fee (au j hj) (bu j hj) (dis j hj) (pos j hj) (small j hj))
    rw [← mul_sum] at low
    exact le_of_mul_le_mul_left (low.trans high) (Nat.cast_pos.mpr big)

theorem bound (I : Finset β) (P Q : β → Finset α)
    (rank : ∀ i ∈ I, (P i).card ≤ k) (small : ∀ i ∈ I, (Q i).card ≤ s)
    (dis : ∀ i ∈ I, Disjoint (P i) (Q i))
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (P i) (Q j)) :
    I.card ≤ (k + s).choose s := by
  let V := (I.biUnion P) ∪ (I.biUnion Q)
  have au : ∀ i ∈ I, P i ⊆ V := fun i h =>
    (subset_biUnion_of_mem P h).trans subset_union_left
  have bu : ∀ i ∈ I, Q i ⊆ V := fun i h =>
    (subset_biUnion_of_mem Q h).trans subset_union_right
  have hi := inequality I P Q au bu small dis cross
  have lo (i : β) (hi : i ∈ I) : fee s k ≤ fee s (P i).card :=
    by
      unfold fee
      apply (div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).mpr
      rw [one_mul, one_mul]
      exact Nat.cast_le.mpr (Nat.choose_le_choose s (Nat.add_le_add_right (rank i hi) s))
  have tot := (sum_le_sum lo).trans hi
  rw [sum_const, nsmul_eq_mul, fee, ← mul_div_assoc, mul_one] at tot
  have rhs := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).mp tot
  rw [one_mul] at rhs
  exact_mod_cast rhs

#print axioms inequality
#print axioms bound
end FractionalDual.Representative.Bollobas
