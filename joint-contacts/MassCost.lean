import MassCommon

/-!
A finite family of masks is free to overlap off the top set.
Only their payment sets on Z have a multiplicity requirement.
Research directed by Fernando Moreno Ruiz.
-/
namespace ManyContacts
open Finset Cobertura Seis Amplitud TripleCharge Positive ContactPrice ContactWeights CoverWeights Presion
variable {α β : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z L X Y : Finset α} {k T a b t d m e z r c : ℕ} {R S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ} {ι : Finset β} {L' D' : β → Finset α}

theorem price (h : Cover H V ω δ) (nn : 0 ≤ δ) (top : Top k V Z ω μ)
    (uv : U ⊆ V \ Z) (pay : (c : ℚ)*(∑ x ∈ Z, ω x) ≤ (∑ x ∈ U, ω x) + 3*δ)
    (e : β → ℕ) (inside : ∀ i ∈ ι, D' i ⊆ V)
    (losses : ∀ i ∈ ι, (∑ x ∈ U \ L' i, ω x) ≤
      (∑ x ∈ D' i, ω x) + μ*e i + 3*δ)
    (cap : ∀ x ∈ Z, loadAt ι D' x ≤ c) :
    (c : ℚ)*Z.card ≤ (common ι L' U).card +
      (∑ i ∈ ι, ((D' i).card : ℚ)) + (∑ i ∈ ι, (e i : ℚ)) +
      3*(ι.card+1:ℚ)*k*δ := by
  have t := excess top inside cap
  have s := damaged ι L' (fun x hx => h.nonneg x (mem_sdiff.mp (uv hx)).1)
  have l := sum_le_sum losses
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at l
  have bound := mass_le (A:=common ι L' U) (ω:=ω) (μ:=μ)
    (fun x hx => top.low _ (uv (commonSub hx)))
  rw [show 3*(ι.card+1:ℚ)*k*δ = k*(3*(ι.card+1:ℚ)*δ) by ring]
  apply clear top (mul_nonneg (by positivity) nn)
  linarith only [t,s,l,bound,pay]

#print axioms price
end ManyContacts
