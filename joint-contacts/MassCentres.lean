import MassCost

/-!
Shared centre masks. If the reference row avoids the top set,
the multiplicity condition holds for every finite family.
Research directed by Fernando Moreno Ruiz.
-/
namespace ManyContacts
open Finset Cobertura Seis Amplitud TripleCharge Positive ContactPrice ContactWeights CoverWeights Presion
variable {α β : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z L X Y : Finset α} {k T a b t d m e z r c : ℕ} {R S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ} {ι : Finset β} {L' D' : β → Finset α}

theorem free (away : Disjoint A Z) (ι : Finset β) (L : β → Finset α) :
    ∀ x ∈ Z, loadAt ι (fun i => L i ∩ A) x ≤ 1 := by
  intro x hx
  have nx := disjoint_right.mp away hx
  simp [loadAt,nx]

theorem centresPay (h : Cover H V ω δ) (nn : 0 ≤ δ) (top : Top k V Z ω μ)
    (ha : A ∈ H) (uv : U ⊆ V \ Z) (out : Disjoint U A)
    (pay : (∑ x ∈ Z, ω x) ≤ (∑ x ∈ U, ω x) + 3*δ)
    (hl : ∀ i ∈ ι, L' i ∈ centres H)
    (cap : ∀ x ∈ Z, loadAt ι (fun i => L' i ∩ A) x ≤ 1) :
    (Z.card : ℚ) ≤ (common ι L' U).card +
      (∑ i ∈ ι, ((L' i ∩ A).card : ℚ)) + 3*(ι.card+1:ℚ)*k*δ := by
  have q := price (L':=L') (D':=fun i => L' i ∩ A) h nn top uv (c:=1)
    (by simpa only [Nat.cast_one,one_mul] using pay)
    (fun _ => 0) (fun _ _ => inter_subset_right.trans (h.inside A ha))
    (fun i hi => by
      simpa only [Nat.cast_zero,mul_zero,add_zero] using centreLoss h ha (hl i hi) (uv.trans sdiff_subset) out) cap
  simpa only [Nat.cast_one,one_mul,Nat.cast_zero,sum_const_zero,add_zero] using q

#print axioms free
#print axioms centresPay
end ManyContacts
