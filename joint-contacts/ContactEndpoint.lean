import ContactJoint
/-!
At the final depth at which six positions are guaranteed, a single veto
works simultaneously for every residual list and all old comparison
lists satisfying the indicated inequalities. No live-pair assertion.
-/
open Finset Cobertura Seis Amplitud TripleCharge CoverWeights Presion
namespace ContactWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {V Z U : Finset α} {k T z : ℕ} {R R₁ R₂ R₃ S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ}

theorem endpoint (h : Cover H V ω δ) (nn : 0 ≤ δ)
    (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (pk : 0 < k) (tk : T ≤ k) (rank : k ≤ 2*T) :
    ∃ Z : Finset α, Z.card = T-(k+1)/2 ∧
      Resiste (remaining H Z) ((k+1)/2 + 1) ∧
      (∃ S, Minima (remaining H Z) S) ∧
      ∀ S, Corta (remaining H Z) S →
      (∀ R, Corta H R → 3*(k : ℚ)+3*(k%2 : ℕ)+4*(quad R).card+12*k*δ < 4*T →
        T < (positive ω (quad S) ∩ triples R).card) ∧
      (∀ R₁ R₂ R₃, Corta H R₁ → Corta H R₂ → Corta H R₃ →
        3*(k : ℚ)+3*(k%2 : ℕ)+4*((quad R₁).card + (quad R₂).card + (quad R₃).card : ℚ)+24*k*δ < 4*T →
        T < (positive ω (quad S) ∩ triples R₁ ∩ triples R₂ ∩ triples R₃).card) := by
  let z := T-(k+1)/2
  obtain ⟨Z,cz,μ,top⟩ := select h hr un pk (by unfold z;omega : z ≤ T) tk
  have res := leftOver (Z:=Z) hr (by unfold z at cz;omega)
  have cut : T-Z.card=(k+1)/2 := by unfold z at cz; omega
  rw [cut] at res
  have count : 2*(Z.card : ℚ)+k+(k%2 : ℕ)=2*T := by
    exact_mod_cast (show 2*Z.card+k+k%2=2*T by unfold z at cz;omega)
  refine ⟨Z,cz,res,Seis.existe res (fun F f => un F f.1) (by omega),?_⟩
  intro S s
  have good := chargedQuad h top.sub s
  constructor
  · intro R ok gap
    apply (Nat.cast_lt (α:=ℚ)).mp
    linarith only [count,one h nn top good ok,gap]
  intro R₁ R₂ R₃ a b c gap
  apply (Nat.cast_lt (α:=ℚ)).mp
  linarith only [count,three h nn top good a b c,gap]

#print axioms endpoint
end ContactWeights
