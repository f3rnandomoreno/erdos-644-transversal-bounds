import CommonBall

/- If a few balls suffice after every veto of a given size, then the
assumed mass and integral resistance cannot coexist. R9, OpenAI Codex
under the direction of Fernando Moreno Ruiz. -/

open Finset Cobertura Seis Presion
namespace CoverWeights.Common

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V X Y A F S : Finset α} {k T n : ℕ} {M δ : ℚ} {ω : α → ℚ}
    {R : Lista α}

variable {μ : ℚ} {l : ℕ} {L : Finset (Finset α)}

theorem outside_balls (hr : Resiste H (T + 1))
    (p : Finset α → Finset α → Prop)
    (cheap : ∀ A ∈ H, ∃ I : Finset α, I.card ≤ l ∧ ∀ B, p A B → ¬ Disjoint B I)
    (centres : ∀ A ∈ L, A ∈ H) (cost : X.card + L.card*l ≤ T) :
    ∃ B ∈ H, Disjoint B X ∧ ∀ A ∈ L, ¬ p A B := by
  induction L using Finset.induction_on generalizing X with
  | empty =>
    obtain ⟨B,hb,bx⟩ := hr X (by simpa using Nat.lt_succ_of_le cost)
    exact ⟨B,hb,bx,by simp⟩
  | @insert A L h ih =>
    obtain ⟨I,sz,cuts⟩ := cheap A (centres A (mem_insert_self _ _))
    rw [card_insert_of_notMem h, Nat.succ_mul] at cost
    have bill : (X ∪ I).card + L.card*l ≤ T := by
      have := card_union_le X I
      omega
    obtain ⟨B,hb,miss,no⟩ := ih (fun A a => centres A (mem_insert_of_mem a)) bill
    obtain ⟨bx,bi⟩ := disjoint_union_right.mp miss
    refine ⟨B,hb,bx,fun F hf => ?_⟩
    rcases mem_insert.mp hf with rfl | fl
    · exact fun path => cuts B path bi
    · exact no _ fl

theorem Head.separation (D : Head V X ω μ) (C : Bill H V ω (2+δ))
    (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k) (nd : 0 ≤ δ)
    (fit : l ≤ k) (price : 3 * n * (k : ℚ) * δ < l)
    (centres : ∀ A ∈ L, A ∈ H) (cost : X.card + L.card*l ≤ T) :
    ∃ B ∈ H, Disjoint B X ∧ ∀ A ∈ L, ¬ Reach H X n A B := by
  refine outside_balls hr (Reach H X n) ?_ centres cost
  intro A ha
  obtain ⟨I,_,ci,hit⟩ := D.ball C ha un nd fit price
  exact ⟨I,ci.le,hit⟩

theorem Head.disconnected (D : Head V X ω μ) (C : Bill H V ω 2)
    (hr : Resiste H (T + 1)) (centres : ∀ A ∈ L, A ∈ H) (cost : X.card + L.card ≤ T) :
    ∃ B ∈ H, Disjoint B X ∧ ∀ A ∈ L, ¬ ∃ n, Reach H X n A B := by
  refine outside_balls (l := 1) hr (fun A B => ∃ n, Reach H X n A B) ?_ centres
    (by simpa using cost)
  intro A ha
  obtain ⟨a,_,hit⟩ := D.component C ha
  exact ⟨{a}, by simp, fun B p miss => disjoint_left.mp miss (hit B p) (mem_singleton_self a)⟩

#print axioms outside_balls
#print axioms Head.separation
#print axioms Head.disconnected
end CoverWeights.Common
