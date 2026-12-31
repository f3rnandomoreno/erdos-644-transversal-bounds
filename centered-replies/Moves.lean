import ThreeStars

/-!
Numerical requirements after the first two replies.
Research directed by Fernando Moreno Ruiz.
-/
namespace Moves
open Finset
variable {α : Type*} [DecidableEq α]

def Route (P Q : Finset α) (w c03 c12 c13 c23 : ℕ) : Prop :=
  ∃ h l : ℕ, P.card ≤ c12+h ∧ Q.card ≤ c12+l ∧ (P ∪ Q).card ≤ c12+h+l ∧
    (P ∩ Q).card ≤ c03 ∧ h ≤ c13 ∧ l ≤ c23 ∧
    (w+h+l ≤ c13+c23 ∨
     w+(P ∩ Q).card+l ≤ c03+c23 ∨
     w+(P ∩ Q).card+h ≤ c03+c13)

end Moves
