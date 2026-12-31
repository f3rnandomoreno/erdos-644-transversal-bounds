import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Numerical part of the López Sanz and OpenAI Codex projection criterion.
The sufficient estimate below uses only adjacent binomial coefficients.
-/
open Finset
namespace ExteriorReview

theorem step {M i a : ℕ} (h : a * (i+1) ≤ M-i) :
    a * M.choose i ≤ M.choose (i+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
  rw [Nat.choose_succ_right_eq, Nat.mul_comm a, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

theorem small_tail {M r : ℕ} (h : 3*r ≤ M) :
    ∑ i ∈ range r, M.choose i < M.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ]
    have := ih (by omega)
    have := step (M := M) (i := r) (a := 2) (by omega)
    omega

theorem power_growth {M r s : ℕ} (h : 5*(r+s) ≤ M) :
    4^s * M.choose r ≤ M.choose (r+s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (step (by omega))

theorem power_upper {N b r : ℕ} (h : N + 4*r ≤ 4*b + 4) :
    N.choose r ≤ 4^r * b.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
    rw [Nat.choose_succ_right_eq, Nat.mul_assoc, Nat.choose_succ_right_eq]
    have a := ih (by omega)
    have z := Nat.mul_le_mul a (show N-r ≤ 4*(b-r) by omega)
    rw [pow_succ]
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using z

theorem choose_interval {M u j : ℕ} (h : u ≤ j) (g : u + j ≤ M) :
    M.choose u ≤ M.choose j := by
  suffices rising : ∀ i, u ≤ i → i ≤ M/2 → M.choose u ≤ M.choose i by
    by_cases small : j ≤ M/2
    · exact rising j h small
    rw [← Nat.choose_symm (show j ≤ M by omega)]
    exact rising _ (by omega) (by omega)
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ i _ ih =>
    intro top
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem sufficient {N b M D r : ℕ} (h : N + 4*r ≤ 4*b + 4)
    (small : 10*r ≤ M) (left : 2*r ≤ D) (right : D+2*r ≤ M) (size : r ≤ b) :
    N.choose r * (∑ i ∈ range r, M.choose i) < M.choose D * b.choose r := by
  have grow := power_growth (r := r) (s := r) (M := M) (by omega)
  have interval := choose_interval (M := M) (u := r+r) (j := D) (by omega) (by omega)
  have g := grow.trans interval
  have a := power_upper h
  have pos : 0 < 4^r * b.choose r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.choose_pos size)
  calc
    _ ≤ 4^r * b.choose r * (∑ i ∈ range r, M.choose i) := Nat.mul_le_mul_right _ a
    _ < 4^r * b.choose r * M.choose r := Nat.mul_lt_mul_of_pos_left (small_tail (by omega)) pos
    _ = 4^r * M.choose r * b.choose r := by rw [Nat.mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ g

#print axioms sufficient
end ExteriorReview
