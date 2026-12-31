import Pressure
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite rational substitute for the compactness argument. Orthogonal
projection onto a kernel needs only induction on a finite set of rows.
-/
open Finset
namespace FractionalDual

abbrev Vec (ι : Type*) := ι → ℚ
abbrev Cut (ι : Type*) := Vec ι × ℚ

structure Law (ι : Type*) [Fintype ι] where
  mass : ι → ℚ
  pos : ∀ i, 0 < mass i
  total : ∑ i, mass i = 1

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
def step (p : Vec ι) (t : ℚ) (q : Vec ι) : Vec ι := fun i => p i - t * q i

namespace Law
variable (M : Law ι)

def dot (p q : Vec ι) := ∑ i, M.mass i * p i * q i

theorem comm (p q : Vec ι) : M.dot p q = M.dot q p := by
  apply sum_congr rfl
  intro i _
  ring

theorem right (p q r : Vec ι) (t : ℚ) :
    M.dot p (step q t r) = M.dot p q - t * M.dot p r := by
  unfold dot
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold step
  ring

theorem left (p q r : Vec ι) (t : ℚ) :
    M.dot (step p t q) r = M.dot p r - t * M.dot q r := by
  rw [M.comm, M.right, M.comm r p, M.comm r q]

theorem square (p q : Vec ι) (t : ℚ) :
    M.dot (step p t q) (step p t q) = M.dot p p - 2*t*M.dot p q + t^2*M.dot q q := by
  rw [M.left, M.right, M.right, M.comm q p]
  ring

theorem nn (p : Vec ι) : 0 ≤ M.dot p p := by
  apply sum_nonneg
  intro i _
  rw [mul_assoc, ← sq]
  exact mul_nonneg (M.pos i).le (sq_nonneg _)

theorem zero {p : Vec ι} (h : M.dot p p = 0) : ∀ q : Vec ι, M.dot p q = 0 := by
  have n : ∀ i ∈ (univ : Finset ι), 0 ≤ M.mass i*p i*p i := by
    intro i _
    rw [mul_assoc, ← sq]
    exact mul_nonneg (M.pos i).le (sq_nonneg _)
  have f := (sum_eq_zero_iff_of_nonneg n).mp h
  intro q
  apply sum_eq_zero
  intro i hi
  by_cases a : p i = 0
  · rw [a, mul_zero, zero_mul]
  have z := f i hi
  rw [mul_assoc, ← sq] at z
  exact False.elim ((mul_pos (M.pos i) (sq_pos_of_ne_zero a)).ne' z)

def ker (E : Finset (Cut ι)) (p : Vec ι) := ∀ j ∈ E, M.dot j.1 p = 0
def eqs (E : Finset (Cut ι)) (p : Vec ι) := ∀ j ∈ E, M.dot j.1 p = j.2
def ok (I : Finset (Cut ι)) (p : Vec ι) := ∀ j ∈ I, j.2 ≤ M.dot j.1 p

theorem project (E : Finset (Cut ι)) (x : Vec ι) :
    ∃ p : Vec ι, M.ker E p ∧ ∀ z, M.ker E z → M.dot p z = M.dot x z := by
  classical
  induction E using Finset.induction_on generalizing x with
  | empty => exact ⟨x, by simp [ker], fun _ _ => rfl⟩
  | @insert j E _ ih =>
    obtain ⟨p,hp,ep⟩ := ih x
    obtain ⟨q,hq,eq⟩ := ih j.1
    have old : ∀ z, M.ker (insert j E) z → M.ker E z :=
      fun z hz k hk => hz k (mem_insert_of_mem hk)
    by_cases h : M.dot j.1 q = 0
    · have hq0 := M.zero ((eq q hq).trans h)
      refine ⟨p, ?_, fun z hz => ep z (old z hz)⟩
      intro k hk
      rcases mem_insert.mp hk with rfl | kE
      · exact (eq p hp).symm.trans (hq0 p)
      exact hp k kE
    let t := M.dot j.1 p / M.dot j.1 q
    refine ⟨step p t q, ?_, ?_⟩
    · intro k hk
      rw [M.right]
      rcases mem_insert.mp hk with rfl | kE
      · exact sub_eq_zero.mpr (div_mul_cancel₀ _ h).symm
      rw [hp k kE, hq k kE, mul_zero, sub_zero]
    intro z hz
    rw [M.left, ep z (old z hz), eq z (old z hz), hz j (mem_insert_self ..), mul_zero, sub_zero]

theorem affine (E : Finset (Cut ι)) (x : Vec ι) (h : M.eqs E x) :
    ∃ p : Vec ι, M.eqs E p ∧ ∀ z, M.eqs E z → M.dot p p ≤ M.dot z z := by
  obtain ⟨q,hq,eq⟩ := M.project E x
  let p := step x 1 q
  have hp : M.eqs E p := by
    intro k hk
    unfold p
    rw [M.right, h k hk, hq k hk, mul_zero, sub_zero]
  refine ⟨p,hp,?_⟩
  intro z hz
  have ker : M.ker E (step p 1 z) := by
    intro k hk
    rw [M.right, hp k hk, hz k hk, one_mul, sub_self]
  have orth : M.dot p (step p 1 z) = 0 := by
    change M.dot (step x 1 q) _ = _
    rw [M.left, eq _ ker, one_mul, sub_self]
  rw [M.right] at orth
  have ns := M.nn (step p 1 z)
  rw [M.square] at ns
  linarith only [orth,ns]

#print axioms affine
end Law
end FractionalDual
