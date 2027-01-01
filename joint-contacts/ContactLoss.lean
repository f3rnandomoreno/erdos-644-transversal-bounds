import ContactThreshold

/-!
For every admissible comparison list, the mass lost when restricting
to its degree-three set is charged to its quadruples, plus one copy
of the surplus above the top threshold. All comparison lists may be
chosen after the top set and the tested subset.
-/
open Finset Cobertura Seis Amplitud TripleCharge CoverWeights Presion
namespace ContactWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {V Z U : Finset α} {k T z : ℕ} {R R₁ R₂ R₃ S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ}

theorem quadInside (h : Cover H V ω δ) (ok : Corta H R) : quad R ⊆ V := by
  intro x hx
  obtain ⟨i,_,xi⟩ := mem_biUnion.mp (mem_filter.mp hx).1
  exact h.inside _ (ok.1 i) xi

theorem upperTop (top : Top k V Z ω μ) (uv : U ⊆ V) :
    (∑ x ∈ U, ω x) ≤ (∑ x ∈ Z, ω x) - μ*Z.card + μ*U.card := by
  let f (x : α) := ω x - μ
  have inside : (∑ x ∈ U ∩ Z, f x) ≤ ∑ x ∈ Z, f x :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun x hx _ => sub_nonneg.mpr (top.high x hx))
  have outside : (∑ x ∈ U \ Z, f x) ≤ 0 := by
    refine sum_nonpos ?_
    intro x hx
    obtain ⟨xu,xz⟩ := mem_sdiff.mp hx
    exact sub_nonpos.mpr (top.low _ (mem_sdiff.mpr ⟨uv xu,xz⟩))
  have bound : (∑ x ∈ U, f x) ≤ ∑ x ∈ Z, f x := by
    linarith only [inside,outside,sum_inter_add_sum_sdiff U Z f]
  unfold f at bound
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at bound
  linarith only [bound]

theorem loss (h : Cover H V ω δ) (top : Top k V Z ω μ)
    (ok : Corta H R) (uv : U ⊆ V \ Z) :
    (∑ x ∈ U, ω x) ≤ (∑ x ∈ U ∩ triples R, ω x) +
      ((∑ x ∈ Z, ω x) - μ*Z.card) + 2*μ*(quad R).card + 3*δ := by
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
  have u := upperTop top ((filter_subset (fun x => 0 < ω x) _).trans qv)
  have tiny : μ * ((positive ω (quad R)).card : ℚ) ≤ μ * (quad R).card :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) top.pos.le
  have cap := mass_le (A:=D ∩ quad R) (ω:=ω) (μ:=μ)
    (fun x hx => top.low _ (dv (mem_inter.mp hx).1))
  have size : μ * ((D ∩ quad R).card : ℚ) ≤ μ * (quad R).card :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inter_subset_right)) top.pos.le
  change (∑ x ∈ positive ω (quad R), ω x) ≤ _ - _ + μ*(positive ω (quad R)).card at u
  have split : (∑ x ∈ U ∩ triples R, ω x) + (∑ x ∈ D, ω x) = ∑ x ∈ U, ω x :=
    sum_inter_add_sum_sdiff U (triples R) ω
  linarith only [charge,u,tiny,cap,size,split,sum_inter_add_sum_sdiff D (quad R) ω]

#print axioms upperTop
#print axioms loss
end ContactWeights
