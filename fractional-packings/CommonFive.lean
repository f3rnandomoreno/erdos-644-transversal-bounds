import CommonExtension
import CommonBall

/- A five-position test, with a sign change at mass two. R9.
Fernando Moreno Ruiz and OpenAI Codex. -/

open Finset Cobertura Seis Presion
namespace CoverWeights.Common

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V X Y A F S : Finset α} {k T n : ℕ} {M δ : ℚ} {ω : α → ℚ}
    {R : Lista α}

variable {i : Idx}

structure Five (H : Set (Finset α)) (R : Lista α) (i : Idx) : Prop where
  blank : R i = ∅
  rows : ∀ j, j ≠ i → R j ∈ H
  cap : ∀ x, (occ R x).card ≤ 3

theorem Five.inside (f : Five H R i) (C : Bill H V ω M) : triples R ⊆ V := by
  intro x hx
  obtain ⟨j,_,mem⟩ := mem_biUnion.mp (mem_filter.mp hx).1
  by_cases ji : j = i
  · simp [ji,f.blank] at mem
  · exact C.inside _ (f.rows j ji) mem

theorem Five.triple_mass (f : Five H R i) (C : Bill H V ω M) :
    5 - 2*M ≤ ∑ x ∈ triples R, ω x := by
  have all (j : Idx) : R j ⊆ V := by
    by_cases ji : j = i
    · simp [ji, f.blank]
    · exact C.inside _ (f.rows _ ji)
  have low := sum_le_sum (s := (univ.erase i)) (fun j hj =>
    C.covers (R j) (f.rows j (mem_erase.mp hj).1))
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), seis] at low
  norm_num [f.blank] at low
  have eq := sum_sdiff (f := ω) (f.inside C)
  rw [C.total] at eq
  linarith only [low, eq, incidence_three all f.cap C]

theorem Five.near (f : Five H R i) (C : Bill H V ω (2+δ))
    (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k) (tk : T ≤ k) (nd : 0 ≤ δ) :
    (T : ℚ) ≤ (triples R).card + k * (3*δ) := by
  apply C.cost hr un tk (f.inside C) (mul_nonneg (by decide : (0 : ℚ) ≤ 3) nd)
  linarith only [f.triple_mass C]

theorem Five.below (f : Five H R i) (C : Bill H V ω M)
    (hr : Resiste H (T + 1)) (nd : M < 2) :
    T < (triples R).card ∧ (T : ℚ) * (5-2*M) ≤ (triples R).card * (M-1) := by
  have large : T < (triples R).card := by
    by_contra! h
    obtain ⟨A,ha,miss⟩ := hr (triples R) (by omega)
    linarith only [C.outside ha (f.inside C) miss, f.triple_mass C, nd]
  obtain ⟨I,sub,ci,best⟩ := heaviest (A := triples R) (B := T) ω large.le
  obtain ⟨A,ha,miss⟩ := hr I (by omega)
  have pay := C.outside ha (sub.trans (f.inside C)) miss
  have wt := top_sum sub best
  rw [ci] at wt
  refine ⟨large,?_⟩
  linarith only [wt,mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg (triples R).card),
    mul_le_mul_of_nonneg_left (f.triple_mass C) (Nat.cast_nonneg T)]

#print axioms Five.triple_mass
#print axioms Five.near
#print axioms Five.below
end CoverWeights.Common
