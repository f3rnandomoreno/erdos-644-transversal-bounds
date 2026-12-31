import DualAverage

open Finset
namespace FractionalDual.Law
variable {ι α : Type*} [Fintype ι] [DecidableEq α]
variable (M : Law ι) {F : ι → Finset α} {m : ℚ}

private theorem lowerMoment (i : ι) :
    (1/2)*M.avg (fun j => two F i j) - ((F i).card : ℚ)/16 ≤
      M.avg (fun j => M.avg (fun k => three F i j k)) := by
  rw [M.avg_three, M.avg_two]
  have h : ∑ a ∈ F i, ((1/2)*M.prob F a - 1/16) ≤ ∑ a ∈ F i, (M.prob F a)^2 :=
    sum_le_sum (fun a _ => by linarith only [sq_nonneg (M.prob F a - 1/4)])
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  linarith only [h]

private theorem upperMoment (T : Tests F m)
    (floor : ∀ i j, (19/20)*m < two F i j)
    (low : ∀ i, M.avg (fun j => two F i j) ≤ (1+1/124)*m) (i : ι) :
    M.avg (fun j => M.avg (fun k => three F i j k)) ≤ (27/155)*m := by
  have h : ∀ j, M.avg (fun k => three F i j k) ≤
      two F i j + (2*(1+1/124)-57/20)*m := by
    intro j
    have e := M.avg_mono (fun k => T.meanTriple floor i j k)
    rw [M.avg_sub, M.avg_add, M.avg_add, M.avg_const, M.avg_const] at e
    linarith only [e,low i,low j]
  have r := M.avg_mono h
  rw [M.avg_add, M.avg_const] at r
  linarith only [r,low i]

/-- Every positive rational law has a support row with mean contact
strictly above (125/124)m. The input inequalities are just Tests. -/
theorem heavy (T : Tests F m) (rank : ∀ i, ((F i).card : ℚ) ≤ 4*m) :
    ∃ i, (1+1/124)*m < M.avg (fun j => two F i j) := by
  by_contra! low
  have small : ∀ i, M.rowMean T.geometry i ≤ 1+1/124 := by
    intro i
    have h : M.rowMean T.geometry i * m = M.avg (fun j => two F i j) := by
      unfold rowMean avg
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      change M.mass j * (two F i j / m) * m = _
      rw [mul_assoc,div_mul_cancel₀ _ T.pos.ne']
    apply le_of_mul_le_mul_right _ T.pos
    rw [h]
    exact low i
  have floor : ∀ i j, (19/20)*m < two F i j := fun i j =>
    (lt_div_iff₀ T.pos).mp (M.floor small i j)
  obtain ⟨i,_⟩ := M.support
  have lo : (19/20)*m ≤ M.avg (fun j => two F i j) := M.avg_lb (fun j => (floor i j).le)
  linarith only [M.lowerMoment (F := F) i, M.upperMoment T floor low i, rank i,lo,T.pos]

#print axioms heavy
end FractionalDual.Law
