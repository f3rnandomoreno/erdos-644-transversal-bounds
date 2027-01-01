import MassMask

/-!
Only the quadruples of the comparison list that actually belong
to U are paid a second time. This term may be bounded off Z.
Research directed by Fernando Moreno Ruiz.
-/
namespace ManyContacts
open Finset Cobertura Seis Amplitud TripleCharge Positive ContactPrice ContactWeights CoverWeights Presion
variable {α β : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z L X Y : Finset α} {k T a b t d m e z r c : ℕ} {R S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ} {ι : Finset β} {L' D' : β → Finset α}

theorem precise (h : Cover H V ω δ) (top : Top k V Z ω μ)
    (ok : Corta H R) (uv : U ⊆ V \ Z) :
    (∑ x ∈ U \ triples R, ω x) ≤ (∑ x ∈ quad R, ω x) + μ*(U ∩ quad R).card + 3*δ := by
  let D := U \ triples R
  have dv : D ⊆ V \ Z := sdiff_subset.trans uv
  have low : (D \ quad R) ⊆ V := sdiff_subset.trans (dv.trans sdiff_subset)
  have cost (x : α) (hx : x ∈ D \ quad R) : (occ R x).card ≤ 2 := by
    obtain ⟨xd,xq⟩ := mem_sdiff.mp hx
    have ne3 := mt es_triple.mpr (mem_sdiff.mp xd).2
    have ne4 := mt es_quad.mpr xq
    have := ok.2 x
    omega
  have charge := deficit h ok low cost
  have qv := quadInside h ok
  have enlarge := sum_le_sum_of_subset_of_nonneg (f:=ω)
    (filter_subset (fun x => 0 < ω x) (quad R)) (fun x hx _ => h.nonneg _ (qv hx))
  have cap := mass_le (A:=D ∩ quad R) (ω:=ω) (μ:=μ)
    (fun x hx => top.low _ (dv (mem_inter.mp hx).1))
  have size : μ * ((D ∩ quad R).card : ℚ) ≤ μ * (U ∩ quad R).card :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card (show D ∩ quad R ⊆ U ∩ quad R from fun _ hx => mem_inter.mpr
        ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩))) top.pos.le
  change (∑ x ∈ D, ω x) ≤ _
  unfold positive at charge
  linarith only [charge,enlarge,cap,size,sum_inter_add_sum_sdiff D (quad R) ω]

theorem single (h : Cover H V ω δ) (top : Top k V Z ω μ)
    (ok : Corta H R) (uv : U ⊆ V \ Z) :
    (∑ x ∈ U \ triples R, ω x) ≤ (∑ x ∈ Z, ω x) - μ*Z.card +
      μ*((quad R).card+(U ∩ quad R).card : ℚ) + 3*δ := by
  linarith only [precise h top ok uv,upperTop top (quadInside h ok)]

#print axioms precise
#print axioms single
end ManyContacts
