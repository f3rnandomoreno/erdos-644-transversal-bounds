import Barrier
open Finset Cobertura Seis ContactWeights CoverWeights Presion ManyContacts
namespace Transfer
variable {α β : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {V Z U : Finset α} {k T : ℕ} {ω : α → ℚ} {μ δ : ℚ}
variable {ι : Finset β} {R : β → Lista α}


theorem obstruction (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (pk : 0 < k) (tk : T ≤ k) (rk : 3*k ≤ 4*T)
    (h : Cover H V ω δ) (nn : 0 ≤ δ) (top : Top k V Z ω μ)
    (good : Charged V Z U ω δ) (count : 2*Z.card+k+k%2=2*T)
    (n : ι.card=6) (ok : ∀ i ∈ ι, Corta H (R i)) :
    3*(k:ℚ) ≤ 1432*((common ι (fun i => triples (R i)) U).card +
      (∑ i ∈ ι, toll U (R i))) + 4608*k*δ + 576 := by
  obtain ⟨j,hj,charge,cost⟩ := heaviestQuad h nn top good n ok
  have low : (k:ℚ) ≤ 4*Z.card+2 := by
    exact_mod_cast (show k ≤ 4*Z.card+2 by omega)
  have nd := mul_nonneg (Nat.cast_nonneg (α:=ℚ) k) nn
  by_cases fit : 2*(quad (R j)).card+k ≤ 2*T
  · have pay := budget hp hr un (ok j hj) tk pk rk h (quadInside h (ok j hj)) fit
    linarith only [pay,charge,cost,low]
  · have big : (k:ℚ) ≤ 4*(quad (R j)).card := by
      exact_mod_cast (show k ≤ 4*(quad (R j)).card by omega)
    linarith only [big,cost,nd,Nat.cast_nonneg (α:=ℚ) k]

#print axioms obstruction
end Transfer
