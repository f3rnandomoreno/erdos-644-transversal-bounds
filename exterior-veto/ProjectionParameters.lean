import ProjectionRange
import Pressure
/-! An integer range for the prescribed-intersection test, including short supports.
All numbers below are natural numbers. The variable v is the number of vetoed points.
The projection lemma is formalized separately in ProjectionProof.lean. -/
namespace ExteriorReview

open Finset
def Criterion (n l R i : ℕ) : Prop :=
  i < l ∧ l + R ≤ n ∧ ∃ b M D : ℕ, R ≤ b ∧ b ≤ n-l ∧
    M+b+l=n ∧ D+b+i=l+R ∧ D ≤ M ∧
    (l+R).choose R * (∑ j ∈ range R, M.choose j) < M.choose D * b.choose R

/-- Explicit interface for the projection lemma of López Sanz and OpenAI Codex. -/
def ProjectInput (α : Type*) [DecidableEq α] : Prop :=
  ∀ (R : Set (Finset α)) (S : Finset α) (l t i : ℕ),
    (∀ X ∈ R, X ⊆ S ∧ X.card = l) → Cobertura.Resiste R (t+1) →
    l+t ≤ S.card → Criterion S.card l (S.card-l-t) i →
    ∃ U ∈ R, ∃ V ∈ R, (U ∩ V).card = i

set_option maxHeartbeats 1300000 in
theorem pressure_range {k T L C v n e : ℕ} (margin : 4*T = 3*k+L)
    (loss : C+4 ≤ L) (allowance : e = (L-C)/4)
    (size : k-e + (T-v) ≤ n) (cap : n ≤ k+(T-v)+C)
    (room : (v+2*C+T ≤ k ∧ 8*L+23*C ≤ k) ∨ (v ≤ L ∧ 22*L ≤ k)) :
    Criterion n (k-e) (n - (k-e) - (T-v)) ((k - (C+2*e))/2) := by
  let l := k-e
  let i := (k - (C+2*e))/2
  let R := n-l-(T-v)
  let b := C+e-1+(k+C+3)/4
  let M := n-l-b
  let D := l+R-b-i
  have vot : v+2*C+T ≤ k := by omega
  have nl : n = l + R + (T-v) := by unfold R l; omega
  have rc : R ≤ C+e := by unfold R l; omega
  have pos : 1 ≤ e := by omega
  have len : 2*(l-i) = k+C ∨ 2*(l-i)=k+C+1 := by unfold i l; omega
  have rd : b+i+2*R ≤ l + R := by unfold b; omega
  have md : D+2*R ≤ M := by unfold D M; omega
  have mt : 10*R ≤ M := by unfold M b; omega
  have rb : R ≤ b := by unfold b; omega
  have bi : l+R+4*R ≤ 4*b+4 := by unfold l b; omega
  have de : D+b+i=l+R := by unfold D; omega
  have me : M+b+l=n := by unfold M; omega
  change Criterion n l R i
  exact ⟨by omega, by omega, b, M, D, rb, by omega, me, de, by omega,
    sufficient bi mt (by omega) md rb⟩
#print axioms pressure_range
end ExteriorReview
