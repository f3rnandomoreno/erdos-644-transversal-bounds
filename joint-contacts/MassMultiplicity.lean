import PriceTogether

/-!
For any finite index set, only multiplicities on the heaviest
sites matter for the excess over the reference weight.
Research directed by Fernando Moreno Ruiz.
-/
namespace ManyContacts
open Finset Cobertura Seis Amplitud TripleCharge Positive ContactPrice ContactWeights CoverWeights Presion
variable {α β : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z L X Y : Finset α} {k T a b t d m e z r c : ℕ} {R S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ} {ι : Finset β} {L' D' : β → Finset α}

def loadAt (ι : Finset β) (D : β → Finset α) (x : α) : ℕ :=
  (ι.filter fun i => x ∈ D i).card

theorem swap (ι : Finset β) (D : β → Finset α) (V : Finset α) (f : α → ℚ) :
    (∑ i ∈ ι, ∑ x ∈ D i ∩ V, f x) = ∑ x ∈ V, (loadAt ι D x : ℚ)*f x := by
  have eq (i : β) : D i ∩ V = V.filter (fun x => x ∈ D i) := by
    ext x; simp only [mem_inter,mem_filter]; tauto
  simp_rw [eq,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem excess (top : Top k V Z ω μ) (inside : ∀ i ∈ ι, D' i ⊆ V)
    (cap : ∀ x ∈ Z, loadAt ι D' x ≤ c) :
    (∑ i ∈ ι, ∑ x ∈ D' i, ω x) ≤
      (c : ℚ)*((∑ x ∈ Z, ω x) - μ*Z.card) + μ*(∑ i ∈ ι, ((D' i).card : ℚ)) := by
  let f := fun x => ω x - μ
  have step (i : β) (hi : i ∈ ι) :
      (∑ x ∈ D' i, ω x) ≤ (∑ x ∈ D' i ∩ Z, f x) + μ*(D' i).card := by
    have low : (∑ x ∈ D' i \ Z, f x) ≤ 0 := by
      refine sum_nonpos ?_
      intro x hx
      obtain ⟨xd,xz⟩ := mem_sdiff.mp hx
      exact sub_nonpos.mpr (top.low x (mem_sdiff.mpr ⟨inside i hi xd,xz⟩))
    have split := sum_inter_add_sum_sdiff (D' i) Z f
    have ge := le_of_eq_of_le split.symm (add_le_of_nonpos_right low)
    unfold f at ge
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at ge
    unfold f
    linarith only [ge]
  have hi := sum_le_sum step
  rw [sum_add_distrib,swap,← mul_sum] at hi
  have le : (∑ x ∈ Z, (loadAt ι D' x : ℚ)*f x) ≤ ∑ x ∈ Z, (c : ℚ)*f x :=
    sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (cap x hx)) (sub_nonneg.mpr (top.high x hx)))
  have eq : (∑ x ∈ Z, (c : ℚ)*f x) = (c : ℚ)*((∑ x ∈ Z, ω x) - μ*Z.card) := by
    rw [← mul_sum]
    unfold f
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm (Z.card : ℚ) μ]
  rw [eq] at le
  exact hi.trans (add_le_add_left le _)

#print axioms swap
#print axioms excess
end ManyContacts
