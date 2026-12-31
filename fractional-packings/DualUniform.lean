import DualExchange

/-!
The uniform margin in rational weighted averages, and a list for which
every row of H has large total contact with a single set of positions.
-/
open Finset Cobertura
namespace FractionalDual
variable {ι α : Type*} [DecidableEq α] {m k N : ℕ} {H : Set (Finset α)}
variable {F : ι → Finset α}

theorem Law.improved [Fintype ι] (M : Law ι) (T : Initial F m)
    (rank : ∀ i, (F i).card ≤ 4*m) :
    ∃ i, 250*(m:ℚ)+1 ≤ 248*M.avg (fun j => two F i j) := by
  let r := fun i => M.avg (fun j => two F i j)
  obtain ⟨i,_,best⟩ := exists_max_image univ r M.support
  refine ⟨i,?_⟩
  have large {d : ℚ} (nn : 0 ≤ d) (low : 250*d < 1) :
      250*((m:ℚ)+d) < 248*r i := by
    have ub (j : ι) : ((F j).card : ℚ) ≤ 4*((m:ℚ)+d) := by
      have t : ((F j).card : ℚ) ≤ 4*(m:ℚ) := by exact_mod_cast rank j
      linarith only [t,nn]
    obtain ⟨j,hj⟩ := M.heavy (T.gain nn low) ub
    have q := best j (mem_univ j)
    unfold r at q ⊢
    linarith only [q,hj]
  have pos := large (d:=0) le_rfl (by norm_num)
  change 250*(m:ℚ)+1 ≤ 248*r i
  by_contra! h
  let d := (248*r i - 250*m + 1)/500
  have nn : 0 ≤ d := by unfold d; linarith only [pos]
  have low : 250*d < 1 := by unfold d; linarith only [h]
  have p := large nn low
  unfold d at p
  linarith only [p,h]

namespace Lists

theorem uniform (hn : 0 < N) (F : Fin N → Finset α) (T : Initial F m)
    (rank : ∀ i, (F i).card ≤ 4*m) :
    ∃ i, N*(250*m+1) ≤ 248*score F univ (F i) := by
  have hp : (0:ℚ) < N := Nat.cast_pos.mpr hn
  let M : Law (Fin N) := ⟨fun _ => (N:ℚ)⁻¹, fun _ => inv_pos.mpr hp,
    by simp [nsmul_eq_mul, mul_inv_cancel₀ hp.ne']⟩
  obtain ⟨i,hi⟩ := M.improved T rank
  have avg : (N:ℚ)*M.avg (fun j => two F i j) = (score F univ (F i):ℚ) := by
    unfold Law.avg score
    rw [mul_sum, Nat.cast_sum]
    apply sum_congr rfl
    intro j _
    change (N:ℚ)*((N:ℚ)⁻¹*two F i j) = two F i j
    rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  have z : (N:ℚ)*(250*(m:ℚ)+1) ≤ 248*(score F univ (F i):ℚ) := by
    linarith only [mul_le_mul_of_nonneg_left hi hp.le,avg]
  exact ⟨i,by exact_mod_cast z⟩

theorem common (hp : P7 H) (hr : Resiste H (3*m+1))
    (hm : 0 < m) (size : ∀ F ∈ H, F.card ≤ k) (rank : k ≤ 4*m) (hn : 0 < N) :
    ∃ F : Fin N → Finset α, ∃ W : Finset (Fin N), W.card + 1 = N ∧
      (∀ j, F j ∈ H) ∧ ∀ A ∈ H, N*(250*m+1) ≤ 248*(score F W A + k) := by
  obtain ⟨F,mem,ex⟩ := exchange hr N
  have sz : ∀ A ∈ H, A.card ≤ 4*m := fun A a => (size A a).trans rank
  have T := (supplied hp hr sz).tests hp hr hm sz F mem
  obtain ⟨i,h⟩ := uniform hn F T (fun j => sz _ (mem j))
  refine ⟨F,univ.erase i,by rw [card_erase_of_mem (mem_univ i), card_fin]; omega,mem,?_⟩
  intro A ha
  have cut : score F univ (F i) = (F i).card + score F (univ.erase i) (F i) := by
    unfold score
    rw [← add_sum_erase _ _ (mem_univ i), inter_self]
  rw [cut] at h
  exact h.trans (Nat.mul_le_mul_left _ (by have := size _ (mem i); have := ex i A ha; omega))

#print axioms Law.improved
#print axioms uniform
#print axioms common
end Lists
end FractionalDual
