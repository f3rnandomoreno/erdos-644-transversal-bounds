import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin

/-!
Seven rows in the even uniform parity family.
The Fano incidence pattern is an explicit hypothesis, including its labelling.
No classification of bad seven-tuples is proved here.
-/

namespace Erdos644.Parity
open Finset

def line : Fin 7 → Finset (Fin 7)
  | 0 => {0,1,2}
  | 1 => {0,3,4}
  | 2 => {0,5,6}
  | 3 => {1,3,5}
  | 4 => {1,4,6}
  | 5 => {2,3,6}
  | 6 => {2,4,5}

theorem line_size : ∀ a, (line a).card = 3 := by decide

theorem degree : ∀ i, (univ.filter fun a => i ∈ line a).card = 3 := by decide

theorem outside : ∀ a b, (line a \ line b).card = (if a = b then 0 else 2) := by
  decide

theorem triple_count (f : Fin 7 → ℕ) :
    (∑ a, ∑ i ∈ line a, f i) = 3 * ∑ i, f i := by
  calc
    _ = ∑ a, ∑ i, if i ∈ line a then f i else 0 := by
      simp only [sum_ite_mem, univ_inter]
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter, sum_const, degree, nsmul_eq_mul, Nat.cast_id]

variable {V : Type*} [DecidableEq V] (E : Fin 7 → Finset V)

def bit (x : V) (i : Fin 7) : ℕ := if x ∈ E i then 1 else 0

def count (a : Fin 7) (x : V) : ℕ := ∑ i ∈ line a, bit E x i

/-- An empty line contributes zero. On each other line, rounding the
incidence count up to the nearest even integer costs at most two in total. -/
theorem point_bound (x : V) (hx : ∃ b, ∀ i ∈ line b, x ∉ E i) :
    (∑ a, count E a x % 2) + 3 * (∑ i, bit E x i) ≤ 12 := by
  obtain ⟨b, hb⟩ := hx
  rw [← triple_count, ← sum_add_distrib]
  calc
    _ ≤ ∑ a : Fin 7, (if a ≠ b then 2 else 0) := by
      apply sum_le_sum
      intro a _
      change count E a x % 2 + count E a x ≤ _
      have h : count E a x ≤ (line a \ line b).card := by
        unfold count bit
        rw [← card_filter]
        apply card_le_card
        intro i hi
        obtain ⟨hi, hix⟩ := mem_filter.mp hi
        exact mem_sdiff.mpr ⟨hi, fun h => hb i h hix⟩
      rw [outside] at h
      by_cases he : a = b
      · simp [he] at h ⊢
        simp [h]
      · simp [he] at h ⊢
        omega
    _ = 12 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h : ∀ b : Fin 7, (univ.filter fun a => a ≠ b).card = 6 := by decide
      rw [h, Nat.cast_id]
      rfl

theorem bit_sum (X : Finset V) (i : Fin 7) :
    (∑ x ∈ X, bit E x i) = (E i ∩ X).card := by
  unfold bit
  rw [sum_ite_mem X (E i) (fun _ => 1), inter_comm, sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]

/-- The symmetric difference has odd cardinality in every region that
meets each row of this line in an odd number of points. -/
theorem region_odd (a : Fin 7) (X : Finset V)
    (hX : ∀ i ∈ line a, (E i ∩ X).card % 2 = 1) :
    (∑ x ∈ X, count E a x % 2) % 2 = 1 := by
  rw [← sum_nat_mod]
  unfold count
  rw [sum_comm]
  simp_rw [bit_sum]
  rw [sum_nat_mod, sum_const_nat hX, line_size]

variable [Fintype V] {k : ℕ}

/-- The size of the symmetric difference of the three rows indexed by line a. -/
def weight (a : Fin 7) : ℕ := ∑ x, count E a x % 2

theorem two_points (a : Fin 7) (X : Finset V)
    (hk : k % 2 = 0) (hu : ∀ i, (E i).card = k)
    (hp : ∀ i, (E i ∩ X).card % 2 = 1) :
    2 ≤ weight E a := by
  have hc : ∀ i, (E i ∩ Xᶜ).card % 2 = 1 := by
    intro i
    have h := sum_add_sum_compl X (fun x => bit E x i)
    simp only [bit_sum, inter_univ, hu] at h
    have := hp i
    omega
  have h₁ := region_odd E a X (fun i _ => hp i)
  have h₂ := region_odd E a Xᶜ (fun i _ => hc i)
  unfold weight
  rw [← sum_add_sum_compl X]
  omega

/-- The seven symmetric differences together use at most three units per
missing incidence from a four-element pattern. Written without subtraction. -/
theorem total_bound (hu : ∀ i, (E i).card = k)
    (hf : ∀ x, ∃ b, ∀ i ∈ line b, x ∉ E i) :
    (∑ a, weight E a) + 3 * (7 * k) ≤ 12 * Fintype.card V := by
  have h := sum_le_sum (s := univ) (fun x _ => point_bound E x (hf x))
  rw [sum_add_distrib, ← mul_sum, sum_comm, sum_comm (f := fun x i => bit E x i)] at h
  simp only [bit_sum, inter_univ, hu, sum_const, nsmul_eq_mul, Nat.cast_id,
    card_univ, Fintype.card_fin] at h
  rw [Nat.mul_comm 12]
  exact h

theorem no_fano_pattern (X : Finset V) (hk : k % 2 = 0)
    (hu : ∀ i, (E i).card = k) (hp : ∀ i, (E i ∩ X).card % 2 = 1)
    (hn : 4 * Fintype.card V ≤ 7 * k + 4)
    (hf : ∀ x, ∃ b, ∀ i ∈ line b, x ∉ E i) : False := by
  have lo : 14 ≤ ∑ a, weight E a := by
    have h := sum_le_sum (s := univ) (fun a _ => two_points E a X hk hu hp)
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, Fintype.card_fin] at h
    exact h
  have hi := total_bound E hu hf
  omega

/-- Every subfamily of at most seven edges has a transversal of size at most two. -/
def P7 (H : Finset (Finset V)) : Prop :=
  ∀ S ⊆ H, S.card ≤ 7 → ∃ T : Finset V, T.card ≤ 2 ∧ ∀ A ∈ S, ∃ x ∈ T, x ∈ A

/-- The classification input is restricted to this family. The conclusion
does not require the seven rows to be distinct or the family to be a full layer. -/
theorem p7_of_classification (H : Finset (Finset V)) (X : Finset V)
    (hk : k % 2 = 0) (hu : ∀ A ∈ H, A.card = k)
    (hp : ∀ A ∈ H, (A ∩ X).card % 2 = 1)
    (hn : 4 * Fintype.card V ≤ 7 * k + 4)
    (classify : ¬ P7 H → ∃ F : Fin 7 → Finset V, (∀ i, F i ∈ H) ∧
      ∀ x, ∃ b, ∀ i ∈ line b, x ∉ F i) : P7 H := by
  by_contra h
  obtain ⟨F, hF, hf⟩ := classify h
  exact no_fano_pattern F X hk (fun i => hu _ (hF i)) (fun i => hp _ (hF i)) hn hf

#print axioms line_size
#print axioms degree
#print axioms outside
#print axioms triple_count
#print axioms point_bound
#print axioms bit_sum
#print axioms region_odd
#print axioms two_points
#print axioms total_bound
#print axioms no_fano_pattern
#print axioms p7_of_classification

end Erdos644.Parity
