import ReviewSplits
import EscapePressure
import EscapeProjection

/- A common first reply for all divisions of the second and third
budgets. The numerical estimates use the same two independent exterior
inputs as EscapePressure and EscapeProjection.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Review
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r s t v u k c T L : ℕ} {F A Y Z X U V : Finset α}
variable {b : ℕ}

theorem diagonal (h : Next H (Common Y) b b F) : AllSplits H Y b F := by
  intro i j ij X x
  obtain ⟨G,⟨hg,last⟩,dis⟩ := h X (by omega)
  exact ⟨G,⟨hg,fun R r => last R (by omega)⟩,dis⟩

/-- With small contact we pay only the unbalanced fraction that cannot be
absorbed by the four classes. The resulting loss is smaller than the
width gain. -/
theorem splitBarrier (hp : P7 H) (hr : Resiste H (T+1))
    (ha : A ∈ H) (ak : A.card=k) (miss : Disjoint A Z)
    (margin : 4*T=3*k+L) (surplus : 2 ≤ L)
    (cost : Z.card+T ≤ k) (ny : Y.card ≤ k+T+c)
    (small : 0 < b → 2*(c+(Z \ Y).card)+10*b+5 ≤ L+k)
    (fit : 5*b+2 ≤ L)
    (pos : 0 < (A \ Y).card)
    (cut : ∀ F ∈ H, Disjoint F Z → ¬AllSplits H Y b F) :
    L + (A \ Y).card ≤ 2*(c+(Z \ Y).card) + 7*b + 2 := by
  have sz := card_sdiff_add_card_inter A Y
  have cp := commonContact hp hr ha miss (by omega) (by omega) cut
  by_cases positive : 0 < b
  · have := small positive
    omega
  omega

theorem projectedSplits (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ny : Y.card ≤ k+T+c) (margin : 4*T = 3*k+L) (surplus : 2 ≤ L)
    (cost : Z.card+2*(c+(Z \ Y).card)+T ≤ k)
    (range : 4*Z.card + 31*(c+(Z \ Y).card)+9*L ≤ 2*k)
    (room : 9*(c+(Z \ Y).card)+28*b+8 ≤ 5*L) :
    ∃ F ∈ H, Disjoint F Z ∧ AllSplits H Y b F := by
  by_contra! no
  obtain ⟨A,a,d,bill⟩ := ExteriorGrowth.escaping (Z:=Z) hp hr un ny margin surplus
    (by omega) ⟨cost,range⟩
  have cp := splitBarrier hp hr a (un A a) d margin surplus (by omega) ny
    (by omega) (by omega) (by omega) no
  omega

theorem robustSplits (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ny : Y.card ≤ k+T+c) (margin : 4*T=3*k+L)
    (cost : Z.card+T ≤ k) (room : 21*(c+(Z \ Y).card)+63*b+17 ≤ 11*L) :
    ∃ F ∈ H, Disjoint F Z ∧ AllSplits H Y b F := by
  by_contra! no
  obtain ⟨A,a,d,wide⟩ := ExteriorPressure.robust (Z:=Z) hp hr un (by omega) ny (by omega)
  have bill := wide A a
  have pos : 0 < (A \ Y).card := by split at bill <;> omega
  rw [ite_eq_left pos] at bill
  have cp := splitBarrier hp hr a (un A a) d margin (by omega) cost ny
    (by omega) (by omega) pos no
  omega

theorem commonFirst (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ny : Y.card ≤ k+T+c) (margin : 4*T=3*k+L) (surplus : 2 ≤ L)
    (range : 35*r+31*c+9*L ≤ 2*k) (room : 9*(c+r)+28*b+8 ≤ 5*L) :
    Resiste {F | F ∈ H ∧ AllSplits H Y b F} (r+1) := by
  intro Z z
  have sub : (Z \ Y).card ≤ Z.card := card_le_card sdiff_subset
  obtain ⟨F,f,d,n⟩ := projectedSplits (Z:=Z) (b:=b) hp hr un ny margin surplus
    (by omega) (by omega) (by omega)
  exact ⟨F,⟨f,n⟩,d⟩

theorem equalPlus (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ny : Y.card ≤ k+T) (margin : 4*T=3*k+L) (surplus : 2 ≤ L) (range : 6*L ≤ k) :
    Resiste {F | F ∈ H ∧ AllSplits H Y (2*((L-2)/13)) F} ((L-2)/13+1) :=
  commonFirst hp hr un (c:=0) ny margin surplus (by omega) (by omega)

#print axioms projectedSplits
#print axioms robustSplits
#print axioms commonFirst
#print axioms equalPlus
end Escape.Review
