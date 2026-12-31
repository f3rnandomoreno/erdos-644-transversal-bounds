import ThresholdSix

/- Iterated deletion of all fourfold points. A chain may use non-minimal
lists. The cost is charged only on points that have not yet been removed.
Fernando Moreno Ruiz, R9. OpenAI Codex. -/

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J G Z : Finset α} {k T w B : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

open Seis
/-- Each new list misses all earlier quadruples. The parameter Z is the
union of the deleted quadruple sets. The ground set is left unrestricted. -/
inductive Chain (H : Set (Finset α)) : ℕ → Finset α → Prop
  | start : Chain H 0 ∅
  | step {n : ℕ} {Z : Finset α} {R : Lista α} :
      Chain H n Z → Corta {F | F ∈ H ∧ Disjoint F Z} R →
      Chain H (n+1) (Z ∪ quad R)

variable {n : ℕ}
theorem chain_gain (ch : Chain H n Z)
    (inside : ∀ F ∈ H, F ⊆ V) (nonneg : ∀ x ∈ V, 0 ≤ ω x)
    (covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x) :
    4^n * (2 - ∑ x ∈ V, ω x) ≤ 2 - ∑ x ∈ V \ Z, ω x := by
  induction ch with
  | start => simp
  | @step n Z R _ ok ih =>
    have mem : ∀ F ∈ {F | F ∈ H ∧ Disjoint F Z}, F ⊆ V \ Z := fun F f _ a =>
      mem_sdiff.mpr ⟨inside F f.1 a, disjoint_left.mp f.2 a⟩
    have cost := weighted_six ok mem (fun x hx => nonneg x (mem_sdiff.mp hx).1)
      (fun F f => covers F f.1)
    have eq : V \ (Z ∪ quad R) = (V \ Z) \ quad R := by
      ext x
      simp only [mem_sdiff,mem_union]
      tauto
    rw [eq, pow_succ]
    linarith only [ih, cost]

theorem chain_price (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (ch : Chain H n Z) (fit : Z.card ≤ T)
    (inside : ∀ F ∈ H, F ⊆ V) (nonneg : ∀ x ∈ V, 0 ≤ ω x)
    (covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x) {y δ : ℚ} (hi : y ≤ 11 / 13)
    (ya : y ≤ ((T - Z.card : ℕ) : ℚ) / k + δ) (hd : 1 / (k : ℚ) ≤ δ) :
    4^n * (2 - ∑ x ∈ V, ω x) ≤ 1 - threshold y + 4 * δ := by
  let K := {F | F ∈ H ∧ Disjoint F Z}
  have sub : K ⊆ H := fun _ h => h.1
  have pk : P7 K := fun L g b => hp L (g.trans sub) b
  have rk : Resiste K (T - Z.card + 1) := by
    intro W hw
    obtain ⟨F, hf, d⟩ := hr (W ∪ Z) (by have := card_union_le W Z; omega)
    exact ⟨F, ⟨hf, (disjoint_union_right.mp d).2⟩, (disjoint_union_right.mp d).1⟩
  have mem : ∀ F ∈ K, F ⊆ V \ Z := fun F f _ a =>
    mem_sdiff.mpr ⟨inside F f.1 a, disjoint_left.mp f.2 a⟩
  have a := modulus pk rk (fun F f => un F f.1) mem
    (fun x xh => nonneg x (mem_sdiff.mp xh).1) (fun F f => covers F f.1) hi ya hd
  linarith only [a, chain_gain ch inside nonneg covers]

#print axioms chain_gain
#print axioms chain_price
end CoverWeights.Chord
