import DualContact

/-!
One empirical distribution that controls the entire family. The finite
exchange estimate also controls the squared distance to any other law.
-/
open Finset Cobertura
namespace FractionalDual.Lists
variable {ι α : Type*} [Fintype ι] [DecidableEq α] {m k N : ℕ} {H : Set (Finset α)}
variable {F : Fin N → Finset α}

def simpleLaw (hn : 0 < N) : Law (Fin N) :=
  ⟨fun _ => (N:ℚ)⁻¹, fun _ => inv_pos.mpr (Nat.cast_pos.mpr hn),
    by simp [nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_pos (α:=ℚ) |>.mpr hn).ne']⟩

theorem measureScore (hn : 0 < N) (F : Fin N → Finset α) (A : Finset α) :
    (N:ℚ)*(simpleLaw hn).contact F A = score F univ A := by
  unfold Law.contact Law.avg score
  rw [mul_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  change (N:ℚ)*((N:ℚ)⁻¹*((A ∩ F i).card:ℚ)) = ((A ∩ F i).card:ℚ)
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul]

theorem localMinimum (hp : P7 H) (hr : Resiste H (3*m+1))
    (hm : 0 < m) (size : ∀ F ∈ H, F.card ≤ k) (rank : k ≤ 4*m) (hn : 0 < N) :
    ∃ F : Fin N → Finset α, (∀ i, F i ∈ H) ∧ ∀ A ∈ H,
      (250*(m:ℚ)+1)/248 ≤ (simpleLaw hn).contact F A + (k:ℚ)/N ∧
      (simpleLaw hn).energy F ≤ (simpleLaw hn).contact F A + (k:ℚ)/N := by
  obtain ⟨F,mem,ex⟩ := exchange hr N
  have sz : ∀ A ∈ H, A.card ≤ 4*m := fun A a => (size A a).trans rank
  have T := (supplied hp hr sz).tests hp hr hm sz F mem
  obtain ⟨j,h⟩ := uniform hn F T (fun j => sz _ (mem j))
  refine ⟨F,mem,?_⟩
  intro A ha
  have n : (0:ℚ) < N := by exact_mod_cast hn
  have bound (i : Fin N) : (simpleLaw hn).contact F (F i) ≤
      (simpleLaw hn).contact F A + (k:ℚ)/N := by
    have e : score F univ (F i) ≤ score F univ A + k := by
      have g := ex i A ha
      have cut (B : Finset α) : score F univ B =
          (B ∩ F i).card + score F (univ.erase i) B := by
        unfold score
        rw [← add_sum_erase _ _ (mem_univ i)]
      rw [cut (F i), inter_self, cut A]
      have := size _ (mem i)
      omega
    apply le_of_mul_le_mul_left _ n
    rw [mul_add, measureScore, measureScore, mul_div_cancel₀ _ n.ne']
    exact_mod_cast e
  constructor
  · apply le_trans _ (bound j)
    apply le_of_mul_le_mul_left _ n
    rw [measureScore]
    have eq : (N:ℚ)*(250*m+1) ≤ 248*(score F univ (F j):ℚ) := by exact_mod_cast h
    linarith only [eq]
  · exact (simpleLaw hn).avg_ub bound

#print axioms measureScore
#print axioms localMinimum
end FractionalDual.Lists
