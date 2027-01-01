import ContactLoss

/-!
Comparison with up to three arbitrary lists chosen after the veto and
the residual witness. The same charge also applies to the contact of
four opposite replies.
-/
open Finset Cobertura Seis Amplitud TripleCharge CoverWeights Presion
namespace ContactWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {V Z U : Finset α} {k T z : ℕ} {R R₁ R₂ R₃ S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ}

private theorem clearTop (top : Top k V Z ω μ) {x y e : ℚ} (nn : 0 ≤ e)
    (bound : μ*x ≤ μ*y + e) : x ≤ y+k*e := by
  rcases le_total x y with a|a
  · exact a.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) nn))
  linarith only [mul_le_mul_of_nonneg_right top.big (sub_nonneg.mpr a),
    mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℚ) k)]

def Charged (V Z U : Finset α) (ω : α → ℚ) (δ : ℚ) : Prop :=
  U ⊆ V \ Z ∧ 3*(∑ x ∈ Z, ω x) ≤ (∑ x ∈ U, ω x) + 3*δ

theorem chargedQuad (h : Cover H V ω δ) (zv : Z ⊆ V) (ok : Corta (remaining H Z) S) :
    Charged V Z (positive ω (quad S)) ω δ := by
  have rest := restrictCover h zv
  have pay := deficit rest ok (empty_subset _) (by simp)
  rw [sum_empty] at pay
  exact ⟨(filter_subset _ _).trans (quadInside rest ok),by linarith only [pay]⟩

theorem one (h : Cover H V ω δ) (nn : 0 ≤ δ) (top : Top k V Z ω μ)
    (good : Charged V Z U ω δ) (ok : Corta H R) :
    3*(Z.card : ℚ) ≤ (U ∩ triples R).card + 2*(quad R).card + 6*k*δ := by
  have cap := mass_le (A:=U ∩ triples R) (ω:=ω) (μ:=μ)
    (fun x hx => top.low _ (good.1 (mem_inter.mp hx).1))
  have floor := sum_le_sum (f:=fun _ => μ) top.high
  rw [sum_const,nsmul_eq_mul] at floor
  rw [show 6*(k : ℚ)*δ = k*(6*δ) by ring]
  apply clearTop top (by linarith only [nn] : 0 ≤ 6*δ)
  linarith only [cap,floor,good.2,loss h top ok good.1]

theorem three (h : Cover H V ω δ) (nn : 0 ≤ δ) (top : Top k V Z ω μ)
    (good : Charged V Z U ω δ) (a : Corta H R₁) (b : Corta H R₂) (c : Corta H R₃) :
    3*(Z.card : ℚ) ≤ (U ∩ triples R₁ ∩ triples R₂ ∩ triples R₃).card +
      2*((quad R₁).card + (quad R₂).card + (quad R₃).card : ℚ) + 12*k*δ := by
  have t := loss h top a good.1
  have u := loss h top b ((inter_subset_left (s₂:=triples R₁)).trans good.1)
  have v := loss h top c ((inter_subset_left (s₂:=triples R₂)).trans
    ((inter_subset_left (s₂:=triples R₁)).trans good.1))
  have cap := mass_le (A:=U ∩ triples R₁ ∩ triples R₂ ∩ triples R₃) (ω:=ω) (μ:=μ)
    (fun x hx => top.low _ (good.1 (mem_inter.mp (mem_inter.mp (mem_inter.mp hx).1).1).1))
  rw [show 12*(k : ℚ)*δ = k*(12*δ) by ring]
  apply clearTop top (by linarith only [nn] : 0 ≤ 12*δ)
  linarith only [cap,good.2,t,u,v]

#print axioms chargedQuad
#print axioms one
#print axioms three
end ContactWeights
