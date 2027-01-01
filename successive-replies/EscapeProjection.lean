import EscapeCut
import ProjectionGrowth

/-!
Projected traces as the first reply. In the small-margin range the
same positive integer budget survives at three successive positions.
Research directed by Fernando Moreno Ruiz.
-/
namespace Escape
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r u T k c L : ℕ} {Y Z : Finset α}

theorem projected (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ny : Y.card ≤ k+T+c) (margin : 4*T = 3*k+L) (surplus : 2 ≤ L)
    (cost : Z.card+2*(c+(Z \ Y).card)+T ≤ k)
    (range : 4*Z.card + 31*(c+(Z \ Y).card)+9*L ≤ 2*k)
    (room : 9*(c+(Z \ Y).card)+56*u+8 ≤ 5*L) :
    ∃ F ∈ H, Disjoint F Z ∧ Next H (Common Y) u u F := by
  by_contra! no
  obtain ⟨A,a,d,bill⟩ := ExteriorGrowth.escaping (Z:=Z) hp hr un ny margin surplus
    (by omega) ⟨cost,range⟩
  have sz := card_sdiff_add_card_inter A Y
  have ka := un A a
  have rd : rounding (A ∩ Y).card ≤ 3 := by unfold rounding; split_ifs <;> omega
  have cap1 : (A ∩ Y).card+rounding (A ∩ Y).card+2*Z.card+2*u ≤ 2*T := by omega
  have cap2 : (A ∩ Y).card+rounding (A ∩ Y).card+6*u ≤ 2*T := by omega
  have cp := contact hp hr a d cap1 cap2 no
  omega

theorem projectedGame (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ny : Y.card ≤ k+T+c) (margin : 4*T=3*k+L) (surplus : 2 ≤ L)
    (range : 35*r+31*c+9*L ≤ 2*k) (room : 9*(c+r)+56*u+8 ≤ 5*L) :
    Game H (Common Y) r u u := by
  intro Z z
  have sub : (Z \ Y).card ≤ Z.card := card_le_card sdiff_subset
  obtain ⟨F,f,d,n⟩ := projected (Z:=Z) (u:=u) hp hr un ny margin surplus
    (by omega) (by omega) (by omega)
  exact ⟨F,⟨f,n⟩,d⟩

theorem equalCosts (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ny : Y.card ≤ k+T) (margin : 4*T=3*k+L) (surplus : 2 ≤ L) (range : 6*L ≤ k) :
    Game H (Common Y) ((L-2)/13) ((L-2)/13) ((L-2)/13) :=
  projectedGame hp hr un (c:=0) ny margin surplus (by omega) (by omega)

theorem projectedInternal (hp : P7 H) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (ny : Y.card ≤ k+T)
    (margin : 4*T=3*k+L) (surplus : 2 ≤ L) (range : 8*L ≤ k)
    (zy : Z ⊆ Y) (cost : T+Z.card ≤ k) (room : 56*u+8 ≤ 5*L) :
    ∃ F ∈ H, Disjoint F Z ∧ Next H (Common Y) u u F := by
  have zero := sdiff_eq_empty_iff_subset.mpr zy
  apply projected hp hr un (c:=0) ny margin surplus
  all_goals rw [zero,card_empty]; omega

#print axioms projected
#print axioms equalCosts
#print axioms projectedInternal
end Escape
