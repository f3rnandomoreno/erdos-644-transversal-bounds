import MassRatio

/-!
Past three comparison lists, use the global half-unit bound instead
of any assumption on multiplicities. This retains a linear common
intersection for six lists at the critical depth with positive slack.
Research directed by Fernando Moreno Ruiz.
-/
namespace ManyContacts
open Finset Cobertura Seis Amplitud TripleCharge Positive ContactPrice ContactWeights CoverWeights Presion
variable {α β : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z L X Y : Finset α} {k T a b t d m e z r c : ℕ} {R S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ} {ι : Finset β} {L' D' : β → Finset α}

variable {R' : β → Lista α}

theorem aggregate (h : Cover H V ω δ) (top : Top k V Z ω μ)
    (good : Charged V Z U ω δ) (ok : ∀ i ∈ ι, Corta H (R' i)) :
    μ*((ι.card : ℚ)*Z.card) ≤
      μ*((common ι (fun i => triples (R' i)) U).card + (∑ i ∈ ι, toll U (R' i))) +
      ((ι.card : ℚ)-3)*((∑ x ∈ Z, ω x)-δ) + 4*(ι.card : ℚ)*δ := by
  let L := fun i => triples (R' i)
  have pay := damaged ι L (fun x hx => h.nonneg x (mem_sdiff.mp (good.1 hx)).1)
  have cost : ∀ i ∈ ι, (∑ x ∈ U \ L i, ω x) ≤ (∑ x ∈ Z, ω x) - μ*Z.card +
      μ*toll U (R' i) + 3*δ := fun i hi => single h top (ok i hi) good.1
  have loss := sum_le_sum cost
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_const,
    nsmul_eq_mul] at loss
  have bound := mass_le (A:=common ι L U) (ω:=ω) (μ:=μ)
    (fun x hx => top.low _ (good.1 (commonSub hx)))
  change μ*_ ≤ μ*((common ι L U).card+_) + _ + _
  linarith only [bound,pay,loss,good.2]

theorem unrestricted (h : Cover H V ω δ) (nn : 0 ≤ δ) (top : Top k V Z ω μ)
    (good : Charged V Z U ω δ) (ok : ∀ i ∈ ι, Corta H (R' i)) (n : 3 ≤ ι.card) :
    (ι.card : ℚ)*Z.card ≤
      (common ι (fun i => triples (R' i)) U).card + (∑ i ∈ ι, toll U (R' i)) +
      k*(((ι.card : ℚ)-3)/2 + 4*ι.card*δ) := by
  have pos : 0 ≤ (ι.card : ℚ)-3 := sub_nonneg.mpr (by exact_mod_cast n)
  have p : 0 ≤ ((ι.card : ℚ)-3)/2 + 4*ι.card*δ :=
    add_nonneg (div_nonneg pos (by norm_num)) (mul_nonneg (by positivity) nn)
  apply clear top p
  linarith only [aggregate h top good ok,mul_le_mul_of_nonneg_left (half h top good) pos]

#print axioms aggregate
#print axioms unrestricted
end ManyContacts
