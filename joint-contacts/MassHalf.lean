import MassLists

/-!
The initial heavy set and the positive residual charge are disjoint.
Keeping both contributions to the total leaves at most half a unit,
plus the cover slack, on the heavy set.
Research directed by Fernando Moreno Ruiz.
-/
namespace ManyContacts
open Finset Cobertura Seis Amplitud TripleCharge Positive ContactPrice ContactWeights CoverWeights Presion
variable {α β : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z L X Y : Finset α} {k T a b t d m e z r c : ℕ} {R S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ} {ι : Finset β} {L' D' : β → Finset α}

theorem half (h : Cover H V ω δ) (top : Top k V Z ω μ)
    (good : Charged V Z U ω δ) :
    2*(∑ x ∈ Z, ω x) ≤ 1 + 2*δ := by
  have dis : Disjoint U Z :=
    disjoint_left.mpr fun _ hx => (mem_sdiff.mp (good.1 hx)).2
  have both := union_subset (good.1.trans sdiff_subset) top.sub
  have cap := sum_le_sum_of_subset_of_nonneg (f:=ω) both (fun x hx _ => h.nonneg x hx)
  rw [sum_union dis] at cap
  linarith only [cap,h.total,good.2]

theorem spread (nn : 0 ≤ δ) (top : Top k V Z ω μ)
    (good : Charged V Z U ω δ) :
    μ*(3*(Z.card : ℚ)-3*k*δ) ≤ (∑ x ∈ U, ω x) := by
  have floor := sum_le_sum (f:=fun _ => μ) top.high
  rw [sum_const,nsmul_eq_mul] at floor
  linarith only [floor,good.2,mul_le_mul_of_nonneg_right top.big nn]

theorem atoms (nn : 0 ≤ δ) (top : Top k V Z ω μ)
    (good : Charged V Z U ω δ) (size : (k : ℚ)*δ < Z.card) :
    0 < (∑ x ∈ U, ω x) ∧
    ∀ x ∈ U, (3*(Z.card : ℚ)-3*k*δ)*ω x ≤ ∑ y ∈ U, ω y := by
  have p : 0 < 3*(Z.card : ℚ)-3*k*δ := by linarith only [size]
  have s := spread nn top good
  refine ⟨lt_of_lt_of_le (mul_pos top.pos p) s,fun x hx => ?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (top.low x (good.1 hx)) p.le).trans s

#print axioms half
#print axioms spread
#print axioms atoms
end ManyContacts
