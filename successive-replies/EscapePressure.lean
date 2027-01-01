import EscapeCut
import ExteriorFinal

/-!
Comparison with exterior pressure after a veto. The first veto can
have an internal part of size k-T without reducing the two later costs.
Research directed by Fernando Moreno Ruiz.
-/
namespace Escape
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r u T k c : ℕ} {Y Z : Finset α}

theorem robust (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ny : Y.card ≤ k+T+c) (cost : T+Z.card ≤ k)
    (room : 33*k+21*c+21*(Z \ Y).card+126*u+17 ≤ 44*T) :
    ∃ F ∈ H, Disjoint F Z ∧ Next H (Common Y) u u F := by
  by_contra! no
  obtain ⟨A,a,d,bill⟩ := ExteriorPressure.robust hp hr un (by omega) ny cost
  have b := bill A a
  have w : 0 < (A \ Y).card := by
    split at b <;> omega
  rw [ite_eq_left w] at b
  have sz := card_sdiff_add_card_inter A Y
  have ka := un A a
  have rd : rounding (A ∩ Y).card ≤ 3 := by unfold rounding; split_ifs <;> omega
  have cap1 : (A ∩ Y).card+rounding (A ∩ Y).card+2*Z.card+2*u ≤ 2*T := by omega
  have cap2 : (A ∩ Y).card+rounding (A ∩ Y).card+6*u ≤ 2*T := by omega
  have cp := contact hp hr a d cap1 cap2 no
  omega

theorem strength (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ny : Y.card ≤ k+T+c) (cost : T+r ≤ k)
    (room : 33*k+21*c+21*r+126*u+17 ≤ 44*T) :
    Game H (Common Y) r u u := by
  intro Z z
  have vz : (Z \ Y).card ≤ Z.card := card_le_card sdiff_subset
  obtain ⟨F,f,d,n⟩ := robust (Z:=Z) (u:=u) hp hr un ny (by omega) (by omega)
  exact ⟨F,⟨f,n⟩,d⟩

theorem internal (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ny : Y.card ≤ k+T+c) (cost : T+Z.card ≤ k) (zy : Z ⊆ Y)
    (room : 33*k+21*c+126*u+17 ≤ 44*T) :
    ∃ F ∈ H, Disjoint F Z ∧ Next H (Common Y) u u F := by
  apply robust hp hr un ny cost
  rw [sdiff_eq_empty_iff_subset.mpr zy,card_empty]
  omega

#print axioms robust
#print axioms strength
#print axioms internal
end Escape
