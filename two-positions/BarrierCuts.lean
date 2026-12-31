import BarrierCost

/-!
Numerical inversion with the actual neighbors of the live trace on
the fixed-pair model. The cut may contain unused points.
-/
namespace PairBarrier
open Finset
variable {α : Type*} [DecidableEq α] {m : ℕ}

def hits (K : Finset (Finset α)) (x y : α) : Prop :=
  ∀ R ∈ K, x ∈ R ∨ y ∈ R

open scoped Classical in
noncomputable def trace (K : Finset (Finset α)) (F : Finset α) :=
  F.filter (fun x => ∃ y, hits K x y)

open scoped Classical in
noncomputable def neighbors (K : Finset (Finset α)) (I Z : Finset α) :=
  Z.filter (fun y => ∃ x ∈ I, hits K x y)

def IsCut (K : Finset (Finset α)) (Z : Finset α) :=
  ∀ x y, hits K x y → x ∈ Z ∨ y ∈ Z

namespace Data
open scoped Classical
variable (M : Data α m)
variable {K : Finset (Finset α)} {F Z : Finset α}

/-- Numerical inequality (5) for every finite cut on the example.
The statement concerns the four old rows, followed by the reply F. -/
theorem inverse_cut (rows : (K : Set (Finset α)) ⊆ M.family) (size : K.card ≤ 4)
    (empty : ∀ x, ∃ R ∈ K, x ∉ R) (cut : IsCut K Z) (f : F ∈ M.family)
    (avoid : Disjoint F Z) :
    let I := trace K F
    let N := neighbors K I Z
    16*m < I.card+N.card+min I.card N.card := by
  dsimp only
  apply M.inverse_four rows size empty f
  · intro x xf y yf h
    exact (cut x y h).elim (disjoint_left.mp avoid xf) (disjoint_left.mp avoid yf)
  intro x xf y _ h
  have xi : x ∈ trace K F := mem_filter.mpr ⟨xf,y,h⟩
  have yz := (cut x y h).resolve_left (disjoint_left.mp avoid xf)
  exact ⟨xi,mem_filter.mpr ⟨yz,x,xi,h⟩⟩

/-- Both one-trace consequences hold at the original 4/5 budget. -/
theorem inverse_payment (rows : (K : Set (Finset α)) ⊆ M.family) (size : K.card ≤ 4)
    (empty : ∀ x, ∃ R ∈ K, x ∉ R) (cut : IsCut K Z) (f : F ∈ M.family)
    (avoid : Disjoint F Z) (cap : Z.card ≤ 8*m) :
    8*m+(8*m-Z.card) < 2*(trace K F).card ∧
    2*(8*m-Z.card) < (trace K F).card := by
  have c := M.inverse_cut rows size empty cut f avoid
  dsimp only at c
  have := card_le_card (show neighbors K (trace K F) Z ⊆ Z from filter_subset _ _)
  omega

#print axioms inverse_cut
#print axioms inverse_payment
end Data
end PairBarrier
