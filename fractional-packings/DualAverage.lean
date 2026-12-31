import DualTests

open Finset
namespace FractionalDual
variable {ι α : Type*} [DecidableEq α]

def inc (F : ι → Finset α) (j : ι) (a : α) : ℚ := if a ∈ F j then 1 else 0

theorem onSet (U : Finset α) (F : ι → Finset α) (j : ι) :
    ∑ a ∈ U, inc F j a = ((U ∩ F j).card : ℚ) := by
  have eq : U.filter (fun a => a ∈ F j) = U ∩ F j := by ext; simp
  unfold inc
  rw [← sum_filter, eq]
  simp

theorem two_sum (F : ι → Finset α) (i j : ι) : two F i j = ∑ a ∈ F i, inc F j a :=
  (onSet _ _ _).symm

theorem three_sum (F : ι → Finset α) (i j k : ι) :
    three F i j k = ∑ a ∈ F i, inc F j a * inc F k a := by
  have eq : (F i).filter (fun a => a ∈ F j) = F i ∩ F j := by ext; simp
  calc
    _ = ∑ a ∈ (F i).filter (fun a => a ∈ F j), inc F k a := by rw [eq,onSet]; rfl
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases h : a ∈ F j <;> simp [inc, h]

namespace Law
variable [Fintype ι] (M : Law ι)

def avg (f : ι → ℚ) := ∑ i, M.mass i * f i

theorem avg_const (c : ℚ) : M.avg (fun _ => c) = c := by
  unfold avg
  rw [← sum_mul, M.total, one_mul]

theorem avg_mul (f : ι → ℚ) (c : ℚ) : M.avg (fun i => f i * c) = M.avg f * c := by
  unfold avg
  rw [sum_mul]
  exact sum_congr rfl (fun i _ => (mul_assoc _ _ _).symm)

theorem avg_lmul (c : ℚ) (f : ι → ℚ) : M.avg (fun i => c * f i) = c * M.avg f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)

theorem avg_add (f g : ι → ℚ) : M.avg (fun i => f i+g i) = M.avg f + M.avg g := by
  unfold avg
  simp only [mul_add,sum_add_distrib]

theorem avg_sub (f g : ι → ℚ) : M.avg (fun i => f i-g i) = M.avg f - M.avg g := by
  unfold avg
  simp only [mul_sub,sum_sub_distrib]

theorem avg_mono {f g : ι → ℚ} (h : ∀ i, f i ≤ g i) : M.avg f ≤ M.avg g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (M.pos i).le)

theorem avg_ub {f : ι → ℚ} {c : ℚ} (h : ∀ i, f i ≤ c) : M.avg f ≤ c :=
  (M.avg_mono (g := fun _ => c) h).trans_eq (M.avg_const c)

theorem avg_lb {f : ι → ℚ} {c : ℚ} (h : ∀ i, c ≤ f i) : c ≤ M.avg f :=
  (M.avg_const c).symm.trans_le (M.avg_mono (f := fun _ => c) h)

theorem avg_sum {β : Type*} (U : Finset β) (f : ι → β → ℚ) :
    M.avg (fun i => ∑ a ∈ U, f i a) = ∑ a ∈ U, M.avg (fun i => f i a) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]

def prob (F : ι → Finset α) (a : α) := M.avg (fun i => inc F i a)

theorem avg_two (F : ι → Finset α) (i : ι) :
    M.avg (fun j => two F i j) = ∑ a ∈ F i, M.prob F a := by
  simp only [two_sum]
  exact M.avg_sum _ (inc F)

theorem avg_three (F : ι → Finset α) (i : ι) :
    M.avg (fun j => M.avg (fun k => three F i j k)) = ∑ a ∈ F i, (M.prob F a)^2 := by
  simp only [three_sum]
  have first : ∀ j, M.avg (fun k => ∑ a ∈ F i, inc F j a * inc F k a) =
      ∑ a ∈ F i, inc F j a * M.prob F a := by
    intro j
    rw [M.avg_sum (F i) (fun k a => inc F j a * inc F k a)]
    exact sum_congr rfl (fun a _ => M.avg_lmul _ _)
  simp_rw [first]
  rw [M.avg_sum (F i) (fun j a => inc F j a * M.prob F a)]
  apply sum_congr rfl
  intro a _
  rw [M.avg_mul, sq]
  rfl

#print axioms avg_three
end Law
end FractionalDual
