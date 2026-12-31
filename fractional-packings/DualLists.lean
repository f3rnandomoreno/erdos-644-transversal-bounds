import DualUniform

/-!
Use of the integral margin for arbitrary finite rational packings.
For 372 positions, removing a position of high mean contact gives an absolute list
length independent of the rank and the cardinality of the ground set.
-/
open Finset Cobertura
namespace FractionalDual
variable {ι α : Type*} [DecidableEq α] {m k N : ℕ} {H : Set (Finset α)}

theorem arithmetic_margin {W : ℚ} (w : 0 ≤ W)
    (test : ∀ d : ℚ, 0 ≤ d → 250*d < 1 → 250*((m:ℚ)+d)*W < 248*k) :
    (250*(m:ℚ)+1)*W ≤ 248*k := by
  by_contra! h
  have t := test 0 le_rfl (by norm_num)
  have wp : 0 < W := by linarith only [t,h]
  let d := (248*k - 250*m*W + 1*W)/(500*W)
  have p : 0 < 500*W := by linarith only [wp]
  have nn : 0 ≤ d := div_nonneg (by linarith only [t,w]) p.le
  have eq : d*(500*W) = 248*k - 250*m*W + 1*W := div_mul_cancel₀ _ p.ne'
  have cost : 250*d < 1 := by
    apply lt_of_mul_lt_mul_right _ wp.le
    linarith only [eq,h]
  linarith only [eq,h,test d nn cost]

theorem integerPacking [Fintype ι] (hp : P7 H) (hr : Resiste H (3*m+1))
    (hm : 0 < m) (hk : 0 < k) (size : ∀ F ∈ H, F.card ≤ k) (rank : k ≤ 4*m)
    (F : ι → Finset α) (mem : ∀ i, F i ∈ H) (β : ι → ℚ) (nn : ∀ i, 0 ≤ β i)
    (cap : ∀ a : α, (∑ i, if a ∈ F i then β i else 0) ≤ 1) :
    (250*(m:ℚ)+1)*(∑ i, β i) ≤ 248*k := by
  have sz : ∀ A ∈ H, A.card ≤ 4*m := fun A a => (size A a).trans rank
  have T := (supplied hp hr sz).tests hp hr hm sz F mem
  apply arithmetic_margin (sum_nonneg (fun i _ => nn i))
  intro d dn cost
  have bound : (k:ℚ) ≤ 4*((m:ℚ)+d) := by
    have r : (k:ℚ) ≤ 4*(m:ℚ) := by exact_mod_cast rank
    linarith only [r,dn]
  have upper := packing (T.gain dn cost) (fun i => Nat.cast_le.mpr (size _ (mem i)))
    (Nat.cast_pos.mpr hk) bound β nn (fun a => by
      simpa only [inc,mul_ite,mul_one,mul_zero] using cap a)
  linarith only [upper]

namespace Lists

theorem short (hp : P7 H) (hr : Resiste H (3*m+1)) (hm : 0 < m)
    (size : ∀ F ∈ H, F.card ≤ 4*m) :
    ∃ F : Fin 372 → Finset α, ∃ W : Finset (Fin 372), W.card = 371 ∧
      (∀ j, F j ∈ H) ∧ ∀ A ∈ H, 371*m+2 ≤ score F W A := by
  obtain ⟨F,W,card,mem,h⟩ := common hp hr hm size le_rfl (N:=372) (by decide)
  refine ⟨F,W,by omega,mem,?_⟩
  intro A ha
  have := h A ha
  omega

theorem long (hp : P7 H) (hr : Resiste H (3*m+1)) (hm : 0 < m) (hk : 0 < k)
    (size : ∀ F ∈ H, F.card ≤ k) (rank : k ≤ 4*m) :
    ∃ F : Fin (186*k) → Finset α, ∃ W : Finset (Fin (186*k)), W.card+1 = 186*k ∧
      (∀ j, F j ∈ H) ∧ ∀ A ∈ H, 250*m*W.card+2*m ≤ 248*score F W A := by
  obtain ⟨F,W,card,mem,h⟩ := common hp hr hm size rank (N:=186*k) (by omega)
  refine ⟨F,W,card,mem,?_⟩
  intro A ha
  have g := h A ha
  conv_lhs at g => rw [← card, add_mul,one_mul]
  have comm : W.card*(250*m) = 250*m*W.card := Nat.mul_comm _ _
  rw [mul_add W.card, comm, Nat.mul_comm W.card 1] at g
  omega

#print axioms arithmetic_margin
#print axioms integerPacking
#print axioms short
#print axioms long
end Lists
end FractionalDual
