import DualLists

/-!
A finite rational cover for H itself. The proof does not reduce H to a
finite subfamily and uses no linear-programming or compactness theorem.
-/
open Finset Cobertura
namespace FractionalDual.Lists
variable {ι α : Type*} [DecidableEq α] {m k : ℕ} {H : Set (Finset α)}
variable (F : ι → Finset α) (W : Finset ι)

/-- Rational weights proportional to the multiplicities in W. -/
def weight (c : ℚ) (a : α) := (∑ j ∈ W, inc F j a)*c

theorem measure (c : ℚ) (A : Finset α) : (∑ a ∈ A, weight F W c a) = (score F W A:ℚ)*c := by
  unfold weight score
  rw [← sum_mul, sum_comm, Nat.cast_sum]
  simp_rw [onSet]

theorem outside (c : ℚ) (a : α) (ha : a ∉ W.biUnion F) : weight F W c a = 0 := by
  have zero : (∑ j ∈ W, inc F j a) = 0 := by
    refine sum_eq_zero ?_
    intro j hj
    exact ite_eq_right (fun aj => ha (mem_biUnion.mpr ⟨j,hj,aj⟩))
  unfold weight
  rw [zero,zero_mul]

theorem capacity (size : ∀ i, (F i).card ≤ k) :
    (W.biUnion F).card ≤ W.card*k ∧ score F W (W.biUnion F) ≤ W.card*k := by
  have cost : (∑ i ∈ W, (F i).card) ≤ W.card*k := by
    simpa using sum_le_sum (s:=W) (fun j _ => size j)
  exact ⟨card_biUnion_le.trans cost,
    (sum_le_sum (s:=W) (fun j _ => show ((W.biUnion F) ∩ F j).card ≤ (F j).card from
      card_le_card inter_subset_right)).trans cost⟩

theorem finiteCover (hp : P7 H) (hr : Resiste H (3*m+1))
    (hm : 0 < m) (hk : 0 < k) (size : ∀ F ∈ H, F.card ≤ k) (rank : k ≤ 4*m) :
    ∃ (Y : Finset α) (w : α → ℚ), Y.card ≤ (186*k-1)*k ∧
      (∀ a, 0 ≤ w a) ∧ (∀ a ∉ Y, w a = 0) ∧
      (∀ A ∈ H, 1 ≤ ∑ a ∈ A, w a) ∧ 125*(m:ℚ)*(∑ a ∈ Y, w a) < 124*k := by
  obtain ⟨G,V,card,mem,high⟩ := long hp hr hm hk size rank
  obtain ⟨cy,cap⟩ := capacity G V (fun j => size _ (mem j))
  let D : ℚ := 250*m*V.card+2*m
  have mp : (0:ℚ) < m := Nat.cast_pos.mpr hm
  have kp : (0:ℚ) < k := Nat.cast_pos.mpr hk
  have dp : 0 < D := add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (by norm_num) mp.le) (Nat.cast_nonneg _)) (mul_pos (by norm_num) mp)
  refine ⟨V.biUnion G,weight G V (248/D),?_,?_,outside G V (248/D),?_,?_⟩
  · rw [show 186*k-1 = V.card by omega]; exact cy
  · intro a
    apply mul_nonneg _ (div_nonneg (by norm_num) dp.le)
    exact sum_nonneg (fun j _ => by unfold inc; split <;> norm_num)
  · intro A ha
    rw [measure, ← mul_div_assoc, le_div_iff₀ dp,one_mul,mul_comm]
    unfold D
    exact_mod_cast high A ha
  rw [measure, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ dp]
  have bound : (score G V (V.biUnion G):ℚ) ≤ V.card*(k:ℚ) := by exact_mod_cast cap
  unfold D
  linarith only [mul_le_mul_of_nonneg_left bound mp.le,mul_pos kp mp]

#print axioms measure
#print axioms outside
#print axioms capacity
#print axioms finiteCover
end FractionalDual.Lists
