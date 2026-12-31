import CommonExchange

/- One transversal per ball, even if the set of paths is infinite.
R9, Fernando Moreno Ruiz and OpenAI Codex. -/

open Finset Cobertura Seis Presion
namespace CoverWeights.Common

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V X Y A F S : Finset α} {k T n : ℕ} {M δ : ℚ} {ω : α → ℚ}
    {R : Lista α}

variable {μ : ℚ} {B G : Finset α} {l : ℕ}

theorem top_sum (ia : X ⊆ A) (best : ∀ x ∈ A \ X, ∀ y ∈ X, ω x ≤ ω y) :
    X.card * (∑ x ∈ A, ω x) ≤ (A.card : ℚ) * ∑ x ∈ X, ω x := by
  have v := heaviest_remainder ia best
  linarith only [v,congrArg (fun y : ℚ => (A.card : ℚ)*y) (sum_sdiff (f := ω) ia)]

theorem Head.ball (D : Head V X ω μ) (C : Bill H V ω (2+δ)) (ha : A ∈ H)
    (un : ∀ F ∈ H, F.card = k) (nd : 0 ≤ δ) (fit : l ≤ k)
    (price : 3 * n * (k : ℚ) * δ < l) :
    ∃ I ⊆ A, I.card = l ∧ ∀ B, Reach H X n A B → ¬ Disjoint B I := by
  obtain ⟨I,ia,ci,best⟩ := heaviest (A := A) (B := l) ω (by rw [un A ha]; exact fit)
  have pay := top_sum ia best
  rw [ci,un A ha] at pay
  have floor := mul_le_mul_of_nonneg_left (C.covers A ha) (Nat.cast_nonneg l)
  refine ⟨I,ia,ci,fun B p miss => ?_⟩
  have sub : I ⊆ A \ B := fun _ hx =>
    mem_sdiff.mpr ⟨ia hx,disjoint_left.mp miss.symm hx⟩
  have small := (C.increasing sub (sdiff_subset.trans (C.inside A ha))).trans (p.loss C D nd)
  linarith only [price,pay,floor,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg k)]

/-- A ball of arbitrary finite radius is hit by one and the same
positive point of the centre when the total mass is exactly two. -/
theorem Head.component (D : Head V X ω μ) (C : Bill H V ω 2) (ha : A ∈ H) :
    ∃ a ∈ A, ∀ B, (∃ n, Reach H X n A B) → a ∈ B := by
  have good : ∃ a ∈ A, 0 < ω a := by
    by_contra! h
    have le := sum_nonpos h
    linarith only [le, C.covers A ha]
  obtain ⟨a,ma,pos⟩ := good
  refine ⟨a,ma,fun B ⟨n,p⟩ => ?_⟩
  by_contra no
  have sub : {a} ⊆ A \ B := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ma,no⟩)
  have le := C.increasing sub (sdiff_subset.trans (C.inside A ha))
  rw [sum_singleton] at le
  have c : Bill H V ω (2+0) := by simpa using C
  linarith only [pos, le, p.loss c D (le_refl 0)]

#print axioms top_sum
#print axioms Head.ball
#print axioms Head.component
end CoverWeights.Common
