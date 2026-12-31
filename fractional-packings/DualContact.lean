import DualUniform

/-!
Comparison of an arbitrary law with a finite list using the point
inclusion probabilities. All coordinates and all averages are rational.
-/
open Finset
namespace FractionalDual.Law
variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]

def contact (M : Law ι) (G : ι → Finset α) (A : Finset α) :=
  M.avg fun i => ((A ∩ G i).card : ℚ)

def energy (M : Law ι) (G : ι → Finset α) :=
  M.avg fun i => M.contact G (G i)

theorem coords (M : Law ι) (G : ι → Finset α) (A : Finset α) :
    M.contact G A = ∑ a ∈ A, M.prob G a := by
  unfold contact
  simp_rw [← onSet]
  exact M.avg_sum A (inc G)

theorem mixed (M : Law ι) (N : Law κ) (G : ι → Finset α) (F : κ → Finset α)
    (S : Finset α) (mem : ∀ i, G i ⊆ S) :
    M.avg (fun i => N.contact F (G i)) = ∑ a ∈ S, M.prob G a * N.prob F a := by
  have move (i : ι) : N.contact F (G i) = ∑ a ∈ S, inc G i a * N.prob F a := by
    rw [coords]
    have eq : S.filter (fun a => a ∈ G i) = G i := by
      ext a
      simp only [mem_filter]
      exact ⟨And.right,fun h => ⟨mem i h, h⟩⟩
    simp only [inc,ite_mul,one_mul,zero_mul,← sum_filter,eq]
  simp_rw [move]
  rw [M.avg_sum S (fun i a => inc G i a * N.prob F a)]
  exact sum_congr rfl fun a _ => M.avg_mul _ _

theorem symmetry (M : Law ι) (N : Law κ) (G : ι → Finset α) (F : κ → Finset α) :
    M.avg (fun i => N.contact F (G i)) = N.avg (fun j => M.contact G (F j)) := by
  unfold contact avg
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [inter_comm, mul_left_comm]

theorem distance (M : Law ι) (N : Law κ) (G : ι → Finset α) (F : κ → Finset α)
    (S : Finset α) (g : ∀ i, G i ⊆ S) (f : ∀ j, F j ⊆ S) :
    (∑ a ∈ S, (M.prob G a - N.prob F a)^2) =
      M.energy G + N.energy F - 2*M.avg (fun i => N.contact F (G i)) := by
  unfold energy
  rw [mixed M M G G S g, mixed N N F F S f, mixed M N G F S g, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

#print axioms coords
#print axioms mixed
#print axioms symmetry
#print axioms distance
end FractionalDual.Law
