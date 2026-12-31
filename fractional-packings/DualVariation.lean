import DualMinimum

open Finset
namespace FractionalDual.Law

private theorem smallStep {α : Type*} (I : Finset α) (a b : α → ℚ)
    (h : ∀ i ∈ I, 0 < a i ∨ (0 ≤ a i ∧ b i ≤ 0)) :
    ∃ r : ℚ, 0 < r ∧ ∀ t : ℚ, 0 < t → t ≤ r → ∀ i ∈ I, t * b i ≤ a i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert j I _ ih =>
    obtain ⟨r,r0,small⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    have hj := h j (mem_insert_self ..)
    by_cases bj : 0 < b j
    · have aj : 0 < a j := hj.resolve_right (fun k => bj.not_ge k.2)
      refine ⟨min r (a j / b j), lt_min r0 (div_pos aj bj), ?_⟩
      intro t t0 tr i hi
      rcases mem_insert.mp hi with rfl | m
      · exact (le_div_iff₀ bj).mp (tr.trans (min_le_right ..))
      exact small t t0 (tr.trans (min_le_left ..)) i m
    refine ⟨r,r0,?_⟩
    intro t t0 tr i hi
    rcases mem_insert.mp hi with rfl | m
    · have neg := mul_nonpos_of_nonneg_of_nonpos t0.le (le_of_not_gt bj)
      exact neg.trans (hj.elim (fun h => h.le) And.left)
    exact small t t0 tr i m

variable {ι : Type*} [Fintype ι] (M : Law ι) {I : Finset (Cut ι)} {p : Vec ι}

theorem firstVariation (pi : M.ok I p)
    (low : ∀ z, M.ok I z → M.dot p p ≤ M.dot z z)
    (q : Vec ι) (active : ∀ j ∈ I, M.dot j.1 p = j.2 → M.dot j.1 q ≤ 0) :
    M.dot p q ≤ 0 := by
  by_contra! h
  have good : ∀ j ∈ I, 0 < M.dot j.1 p - j.2 ∨
      (0 ≤ M.dot j.1 p - j.2 ∧ M.dot j.1 q ≤ 0) := by
    intro j hj
    rcases (pi j hj).eq_or_lt with e|l
    · exact Or.inr ⟨sub_nonneg.mpr e.le, active j hj e.symm⟩
    exact Or.inl (sub_pos.mpr l)
  obtain ⟨r,r0,small⟩ := smallStep I (fun j => M.dot j.1 p - j.2) (fun j => M.dot j.1 q) good
  let t := min r (M.dot p q / (1 + M.dot q q))
  have pos : 0 < 1 + M.dot q q := by linarith only [M.nn q]
  have t0 : 0 < t := lt_min r0 (div_pos h pos)
  have pay : t * (1 + M.dot q q) ≤ M.dot p q := (le_div_iff₀ pos).mp (min_le_right ..)
  have ok : M.ok I (step p t q) := by
    intro j hj
    rw [M.right]
    have z : t * M.dot j.1 q ≤ M.dot j.1 p - j.2 := small t t0 (min_le_left ..) j hj
    linarith only [z]
  have cheap := low _ ok
  rw [M.square] at cheap
  linarith only [mul_le_mul_of_nonneg_left pay t0.le, cheap, sq_nonneg t, mul_pos t0 h]

/-- Every strict direction on the active cuts is a strict first-order
ascent direction when subtracted from the minimizer. -/
theorem strictVariation (pi : M.ok I p) (pos : 0 < M.dot p p)
    (low : ∀ z, M.ok I z → M.dot p p ≤ M.dot z z)
    (q : Vec ι) (active : ∀ j ∈ I, M.dot j.1 p = j.2 → M.dot j.1 q < 0) :
    M.dot p q < 0 := by
  classical
  let A := I.filter fun j => M.dot j.1 p = j.2
  have good : ∀ j ∈ A, 0 < - M.dot j.1 q ∨
      (0 ≤ - M.dot j.1 q ∧ M.dot j.1 p ≤ 0) := by
    intro j hj
    obtain ⟨ji,eq⟩ := mem_filter.mp hj
    exact Or.inl (neg_pos.mpr (active j ji eq))
  obtain ⟨r,r0,small⟩ := smallStep A (fun j => - M.dot j.1 q) (fun j => M.dot j.1 p) good
  have a : ∀ j ∈ I, M.dot j.1 p = j.2 → M.dot j.1 (step q (-r) p) ≤ 0 := by
    intro j ji eq
    rw [M.right]
    have h : r*M.dot j.1 p ≤ -M.dot j.1 q := small r r0 le_rfl j (mem_filter.mpr ⟨ji,eq⟩)
    linarith only [h]
  have b := M.firstVariation pi low _ a
  rw [M.right] at b
  linarith only [b, mul_pos r0 pos]

#print axioms strictVariation
end FractionalDual.Law
