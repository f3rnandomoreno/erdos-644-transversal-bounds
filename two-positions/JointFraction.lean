import JointReader
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/-!
The same restricted family has fractional transversal number two.
The two disjoint references certify the lower bound and constant
weights attain it. The field of weights here is the rationals.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura
variable {α : Type*} [DecidableEq α] {m T₀ : ℕ} (M : Data α m)
variable {W : Finset α}

theorem fractional (good : M.Good W T₀) :
    (∀ ω : α → ℚ, (∀ F ∈ M.trim W, 1 ≤ ∑ x ∈ F, ω x) → 2 ≤ ∑ x ∈ M.W, ω x) ∧
    ∃ ω : α → ℚ, (∀ x, 0 ≤ ω x) ∧ (∀ F ∈ M.trim W, ∑ x ∈ F, ω x = 1) ∧
      ∑ x ∈ M.W, ω x = 2 := by
  constructor
  · intro ω covers
    rw [Data.W,sum_union M.sep]
    linarith only [covers _ good.left,covers _ good.right]
  have pos : 0 < (10*m:ℕ) := by have := M.pos; omega
  have pq : 0 < ((10*m:ℕ):ℚ) := Nat.cast_pos.mpr pos
  let ω : α → ℚ := fun _ => 1 / ((10*m:ℕ):ℚ)
  have pay (F : Finset α) (f : F ∈ M.trim W) : ∑ x ∈ F, ω x = 1 := by
    unfold ω
    rw [sum_const,M.uniform f.1,nsmul_eq_mul,one_div,mul_inv_cancel₀ pq.ne']
  refine ⟨ω,fun _ => (one_div_pos.mpr pq).le,pay,?_⟩
  rw [Data.W,sum_union M.sep,pay _ good.left,pay _ good.right]
  norm_num

theorem simultaneous_example (margin : 3*(10*m)+2 ≤ 4*T₀) (small : 3*T₀<23*m) :
    ∃ W, M.Good W T₀ ∧ M.JointBarrier W T₀ ∧
      (∀ ω : α → ℚ, (∀ F ∈ M.trim W, 1 ≤ ∑ x ∈ F, ω x) → 2 ≤ ∑ x ∈ M.W, ω x) ∧
      ∃ ω : α → ℚ, (∀ x, 0 ≤ ω x) ∧ (∀ F ∈ M.trim W, ∑ x ∈ F, ω x = 1) ∧
        ∑ x ∈ M.W, ω x = 2 := by
  obtain ⟨W,good⟩ := M.good_exists margin small
  exact ⟨W,good,M.joint_barrier good small,M.fractional good⟩

#print axioms fractional
#print axioms simultaneous_example
end PairBarrier.Data
