import VariableRank
import DualTests

/-!
The unsorted three-point test follows from the integer argument.
The order of the three contacts is arbitrary, even for repeated rows.
-/
namespace FractionalDual.ColumnCore
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {m : ℕ} {H : Set (Finset α)}
variable {A B C : Finset α}

private theorem permute {p q r h : ℕ}
    (ineq : 375*m + 75*h < 225*max p (max q r) ∨
      375*m + 150*h + 75*min p (min q r) < 150*(p+q+r)) :
    Triangle m h r q p := by
  have move : 5*m+h < 3*r ∨ 5*m+h < 3*q ∨ 5*m+h < 3*p ∨
      5*m+2*h < r+2*q+2*p ∨ 5*m+2*h < 2*r+q+2*p ∨ 5*m+2*h < 2*r+2*q+p := by
    omega
  unfold Triangle
  exact_mod_cast move

theorem tri (hp : P7 H) (hr : Resiste H (3*m+1))
    (size : ∀ F ∈ H, F.card ≤ 4*m) (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H) :
    Triangle m (((A ∩ B) ∩ C).card : ℚ) ((A ∩ B).card) ((A ∩ C).card) ((B ∩ C).card) :=
  permute (triangle (g:=375*m) hp hr size (by omega) (by omega) ha hb hc)

#print axioms tri
end FractionalDual.ColumnCore
