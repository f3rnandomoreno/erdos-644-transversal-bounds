import MassLoss

/-!
Arbitrarily many comparison lists of multiplicity at most three on
the heavy set. The size of an intersection with U, not necessarily
the whole quadruple set, is counted a second time.
Research directed by Fernando Moreno Ruiz.
-/
namespace ManyContacts
open Finset Cobertura Seis Amplitud TripleCharge Positive ContactPrice ContactWeights CoverWeights Presion
variable {α β : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z L X Y : Finset α} {k T a b t d m e z r c : ℕ} {R S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ} {ι : Finset β} {L' D' : β → Finset α}

variable {R' : β → Lista α}

def toll (U : Finset α) (R : Lista α) : ℚ :=
  (quad R).card + (U ∩ quad R).card

theorem bounded (h : Cover H V ω δ) (nn : 0 ≤ δ) (top : Top k V Z ω μ)
    (good : Charged V Z U ω δ) (ok : ∀ i ∈ ι, Corta H (R' i))
    (cap : ∀ x ∈ Z, loadAt ι (fun i => quad (R' i)) x ≤ 3) :
    3*(Z.card : ℚ) ≤ (common ι (fun i => triples (R' i)) U).card +
      (∑ i ∈ ι, toll U (R' i)) + 3*(ι.card+1:ℚ)*k*δ := by
  have pay := price (L':=fun i => triples (R' i)) (D':=fun i => quad (R' i))
    h nn top good.1 (c:=3) (by simpa only [Nat.cast_ofNat] using good.2)
    (fun i => (U ∩ quad (R' i)).card) (fun i hi => quadInside h (ok i hi))
    (fun i hi => precise h top (ok i hi) good.1) cap
  simp only [Nat.cast_ofNat] at pay
  unfold toll
  rw [sum_add_distrib,← add_assoc]
  exact pay

theorem boundedEndpoint (h : Cover H V ω δ) (nn : 0 ≤ δ) (top : Top k V Z ω μ)
    (good : Charged V Z U ω δ) (ok : ∀ i ∈ ι, Corta H (R' i))
    (cap : ∀ x ∈ Z, loadAt ι (fun i => quad (R' i)) x ≤ 3)
    (count : 2*Z.card+k+k%2 = 2*T)
    (room : 3*(k : ℚ)+3*(k%2 : ℕ)+2*(∑ i ∈ ι, toll U (R' i))+
      6*(ι.card+1:ℚ)*k*δ < 4*T) :
    T < (common ι (fun i => triples (R' i)) U).card := by
  have ct : 2*(Z.card : ℚ)+k+(k%2 : ℕ)=2*T := by exact_mod_cast count
  apply (Nat.cast_lt (α:=ℚ)).mp
  linarith only [bounded h nn top good ok cap,ct,room]

#print axioms bounded
#print axioms boundedEndpoint
end ManyContacts
