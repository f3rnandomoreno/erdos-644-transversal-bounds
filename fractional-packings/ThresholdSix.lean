import ThresholdEndpoint
import ChordModulus

/- Fernando Moreno Ruiz, R9. OpenAI Codex. Weighted six-positions
accounting and the price of removing an entire set of quadruples. -/

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J G Z : Finset α} {k T w B : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

open Seis
variable {R : Lista α}

theorem weighted_six (ok : Corta H R)
    (inside : ∀ F ∈ H, F ⊆ V) (nonneg : ∀ x ∈ V, 0 ≤ ω x)
    (covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x) :
    6 + (∑ x ∈ V \ quad R, ω x) ≤ 4 * (∑ x ∈ V, ω x) := by
  have upto : quad R ⊆ V := by
    intro x hx
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp (mem_filter.mp hx).1
    exact inside _ (ok.1 i) xi
  have inc (i : Idx) : V.filter (fun x => x ∈ R i) = R i := by
    ext x
    exact mem_filter.trans ⟨And.right, fun a => ⟨inside _ (ok.1 i) a, a⟩⟩
  have eq : ∑ x ∈ V, ((occ R x).card : ℚ) * ω x =
      ∑ i : Idx, ∑ x ∈ R i, ω x := by
    simp_rw [occ, card_filter, Nat.cast_sum, sum_mul]
    rw [sum_comm]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      ← sum_filter, inc]
  have low := sum_le_sum (s := (univ : Finset Idx)) (fun i _ => covers _ (ok.1 i))
  rw [sum_const, nsmul_eq_mul, seis] at low
  have upper (x : α) (hx : x ∈ V) :
      ((occ R x).card : ℚ) * ω x ≤ 3 * ω x + if x ∈ quad R then ω x else 0 := by
    by_cases h : x ∈ quad R
    · rw [ite_eq_left h, es_quad.mp h]
      push_cast
      linarith
    · rw [ite_eq_right h, add_zero]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show (occ R x).card ≤ 3 by
          have := ok.2 x
          rw [es_quad] at h
          omega)) (nonneg x hx)
  have high := sum_le_sum upper
  have eq' : V.filter (fun x => x ∈ quad R) = quad R := by
    ext x
    exact mem_filter.trans ⟨And.right,fun a => ⟨upto a,a⟩⟩
  rw [eq, sum_add_distrib, ← mul_sum, ← sum_filter, eq'] at high
  push_cast at low
  linarith only [low, high, sum_sdiff (f := ω) upto]

theorem zero_six (ok : Corta H R) (qzero : (quad R).card = 0)
    (inside : ∀ F ∈ H, F ⊆ V) (nonneg : ∀ x ∈ V, 0 ≤ ω x)
    (covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x) :
    2 ≤ ∑ x ∈ V, ω x := by
  have h := weighted_six ok inside nonneg covers
  rw [card_eq_zero.mp qzero, sdiff_empty] at h
  linarith only [h]

theorem small_six (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (ok : Corta H R) (fit : (quad R).card ≤ T)
    (inside : ∀ F ∈ H, F ⊆ V) (nonneg : ∀ x ∈ V, 0 ≤ ω x)
    (covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x) {y δ : ℚ} (hi : y ≤ 11 / 13)
    (ya : y ≤ ((T - (quad R).card : ℕ) : ℚ) / k + δ) (hd : 1 / (k : ℚ) ≤ δ) :
    7 + threshold y ≤ 4 * (∑ x ∈ V, ω x) + 4 * δ := by
  let K := {F | F ∈ H ∧ Disjoint F (quad R)}
  have sub : K ⊆ H := fun _ h => h.1
  have pk : P7 K := fun L g b => hp L (g.trans sub) b
  have rk : Resiste K (T - (quad R).card + 1) := by
    intro Z hz
    obtain ⟨F, hf, d⟩ := hr (Z ∪ quad R) (by have := card_union_le Z (quad R); omega)
    exact ⟨F, ⟨hf, (disjoint_union_right.mp d).2⟩, (disjoint_union_right.mp d).1⟩
  have mem : ∀ F ∈ K, F ⊆ V \ quad R := fun F f _ a =>
    mem_sdiff.mpr ⟨inside F f.1 a, disjoint_left.mp f.2 a⟩
  have a := modulus pk rk (fun F f => un F f.1) mem
    (fun x xh => nonneg x (mem_sdiff.mp xh).1) (fun F f => covers F f.1) hi ya hd
  linarith only [a, weighted_six ok inside nonneg covers]

#print axioms weighted_six
#print axioms zero_six
#print axioms small_six
end CoverWeights.Chord
