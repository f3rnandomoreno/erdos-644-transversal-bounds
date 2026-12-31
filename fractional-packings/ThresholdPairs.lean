import DualRepresentative
import Mathlib.Data.Nat.Choose.Basic

/- A proof of the classical set-pairs inequality of Bollobás using
deletion of the first point. Fernando Moreno Ruiz, R9. OpenAI Codex. -/

open Finset
namespace FractionalDual.Representative.Bollobas
variable {α β : Type*} [DecidableEq α] {U A B : Finset α} {s k : ℕ}

def fee (s a : ℕ) : ℚ := 1 / (((a+s).choose s) : ℚ)

theorem fee_pos (s a : ℕ) : 0 < fee s a :=
  div_pos (by norm_num) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

theorem fee_step (s a : ℕ) (p : 0 < a) :
    (a : ℚ) * fee s (a - 1) = ((a : ℚ) + s) * fee s a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  unfold fee
  rw [Nat.succ_sub_one, ← mul_div_assoc, ← mul_div_assoc, mul_one, mul_one]
  apply (div_eq_div_iff
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)) : (0 : ℚ) < (b+s).choose s).ne'
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)) : (0 : ℚ) < (b.succ+s).choose s).ne').mpr
  have eq := Nat.choose_mul_succ_eq (b+s) s
  rw [show b + s + 1 - s = b.succ by omega, show b + s + 1 = b.succ + s by omega] at eq
  exact_mod_cast (show b.succ * (b.succ+s).choose s =
    (b.succ + s) * (b+s).choose s by rw [Nat.mul_comm, ← eq, Nat.mul_comm])

theorem delete_fee (au : A ⊆ U) (bu : B ⊆ U) (dis : Disjoint A B)
    (pa : 0 < A.card) (small : B.card ≤ s) :
    (U.card : ℚ) * fee s A.card ≤
      ∑ x ∈ U, (if x ∉ B then fee s (A.erase x).card else 0) := by
  have eq (x : α) : (if x ∉ B then fee s (A.erase x).card else 0) =
      fee s A.card + (if x ∈ A then fee s (A.card - 1) - fee s A.card else 0) -
        (if x ∈ B then fee s A.card else 0) := by
    by_cases xa : x ∈ A
    · have nb := disjoint_left.mp dis xa
      simp only [xa, nb, card_erase_of_mem, not_false_eq_true, ite_true, ite_false]
      ring
    · by_cases xb : x ∈ B <;> simp [xa, xb]
  have subA : U.filter (fun x => x ∈ A) = A := by
    ext x
    exact mem_filter.trans ⟨And.right, fun a => ⟨au a,a⟩⟩
  have subB : U.filter (fun x => x ∈ B) = B := by
    ext x
    exact mem_filter.trans ⟨And.right, fun b => ⟨bu b,b⟩⟩
  simp_rw [eq]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, subA, subB]
  simp only [sum_const, nsmul_eq_mul]
  have q := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (fee_pos s A.card).le
  linarith only [q, fee_step s A.card pa]

#print axioms delete_fee
end FractionalDual.Representative.Bollobas
