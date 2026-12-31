import Pressure

/-!
Five supplementary omission sets after retaining a reference and a
base row. The two sides are allowed to use arbitrary incidence maps.
Research directed by Fernando Moreno Ruiz.
-/
namespace FiveMasks
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ}

def fiber (X : Finset α) (p : α → Finset ι) (i : ι) : Finset α :=
  X.filter (fun x => i ∈ p x)

structure Scheme (α ι : Type*) [DecidableEq α] [DecidableEq ι] (m : ℕ) where
  pos : 0 < m
  I : Finset ι
  X : Finset α
  Y : Finset α
  U : Finset α
  V : Finset α
  p : α → Finset ι
  q : α → Finset ι
  five : I.card=5
  nx : X.card=9*m
  ny : Y.card=9*m
  ux : U ⊆ X
  vy : V ⊆ Y
  ten : U.card+V.card=10*m
  pi : ∀ x ∈ X, p x ⊆ I
  qi : ∀ y ∈ Y, q y ⊆ I
  cost : ∀ i ∈ I, (fiber X p i).card + (fiber Y q i).card = 8*m
  xx : ∀ x ∈ X, ∀ u ∈ U, (p x ∩ p u).Nonempty
  xy : ∀ x ∈ X, ∀ y ∈ Y, x ∈ U ∨ y ∈ V → (p x ∩ q y).Nonempty

end FiveMasks
