import ThresholdChain

/- Endpoint estimate after successive deletions of quadruples.
Fernando Moreno Ruiz, R9. OpenAI Codex. -/

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J G Z : Finset α} {k T w B : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

variable {n D : ℕ}

theorem residual_endpoint (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (ch : Chain H n Z) (fit : Z.card ≤ T)
    (inside : ∀ F ∈ H, F ⊆ V) (nonneg : ∀ x ∈ V, 0 ≤ ω x)
    (covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x)
    (above : 5 * k ≤ 6 * (T - Z.card) + D) :
    1450 * (k : ℚ) * 4^n * (2 - ∑ x ∈ V, ω x) ≤ 47 * k + 754 * D + 696 := by
  let K := {F | F ∈ H ∧ Disjoint F Z}
  have sub : K ⊆ H := fun _ h => h.1
  have pk : P7 K := fun L g b => hp L (g.trans sub) b
  have rk : Resiste K (T - Z.card + 1) := by
    intro W hw
    obtain ⟨F, hf, d⟩ := hr (W ∪ Z) (by have := card_union_le W Z; omega)
    exact ⟨F, ⟨hf, (disjoint_union_right.mp d).2⟩, (disjoint_union_right.mp d).1⟩
  have mem : ∀ F ∈ K, F ⊆ V \ Z := fun F f _ a =>
    mem_sdiff.mpr ⟨inside F f.1 a, disjoint_left.mp f.2 a⟩
  have a := endpoint_uniform pk rk (fun F f => un F f.1) mem
    (fun x xh => nonneg x (mem_sdiff.mp xh).1) (fun F f => covers F f.1) above
  have step := mul_le_mul_of_nonneg_left (chain_gain ch inside nonneg covers)
    (Nat.cast_nonneg k)
  linarith only [a, step]

#print axioms residual_endpoint
end CoverWeights.Chord
