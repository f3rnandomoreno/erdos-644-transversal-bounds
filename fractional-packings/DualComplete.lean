import ColumnThird
import TriangleBridge
import ProductProof
import DualBound

/-!
The four-row test and the fractional packing bound need no assumptions
on the support size, the minimum six-row count or an external inequality.
The earlier local arguments have been formalized for rank at most 4m.
-/
open Finset Cobertura
namespace FractionalDual
variable {ι α : Type*} [DecidableEq α] {m : ℕ} {H : Set (Finset α)}

theorem supplied (hp : P7 H) (hr : Resiste H (3*m+1))
    (size : ∀ F ∈ H, F.card ≤ 4*m) : Published H m where
  col := ColumnCore.column hp hr size
  prod := Query.productInput hp hr size
  tri _ ha _ hb _ hc := ColumnCore.tri hp hr size ha hb hc

/-- Rational fractional matching bound, with all local inputs discharged. -/
theorem main [Fintype ι] {k : ℕ}
    (hp : P7 H) (hr : Resiste H (3*m+1)) (hm : 0 < m) (hk : 0 < k)
    (size : ∀ F ∈ H, F.card ≤ k) (rank : k ≤ 4*m)
    (F : ι → Finset α) (mem : ∀ i, F i ∈ H) (β : ι → ℚ) (nn : ∀ i, 0 ≤ β i)
    (cap : ∀ a : α, (∑ i, if a ∈ F i then β i else 0) ≤ 1) :
    125*(m:ℚ)*(∑ i, β i) < 124*k := by
  have sz : ∀ A ∈ H, A.card ≤ 4*m := fun A ha => (size A ha).trans rank
  exact bound (supplied hp hr sz) hp hr hm hk size rank F mem β nn cap

#print axioms supplied
#print axioms main
end FractionalDual
