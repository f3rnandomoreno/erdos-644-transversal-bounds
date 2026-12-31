import FiveFinal
import HighTransfer

/-!
Sharp positive direction for the two-position test. The negative
direction at equality is obtained by adjoining a second base row
to a witness retaining just one reference.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {L : Finset (Finset α)} {Z : Finset α} {R : Lista α}

theorem retain_high (rows : ∀ i, R i ∈ M.family)
    (few : load R < 8*m) (i j : Idx)
    (sub : (L : Set (Finset α)) ⊆ M.family) (small : L.card ≤ 5) :
    Covered (insert (R i) (insert (R j) L)) :=
  M.high_transfer (fun s => FiveMasks.bound s) rows few i j sub small

theorem trim_high (rows : ∀ i, R i ∈ M.trim Z)
    (few : load R < 8*m) (i j : Idx)
    (sub : (L : Set (Finset α)) ⊆ M.trim Z) (small : L.card ≤ 5) :
    Covered (insert (R i) (insert (R j) L)) :=
  M.retain_high (fun a => (rows a).1) few i j (fun _ q => (sub q).1) small

#print axioms retain_high
#print axioms trim_high
end PairBarrier.Data
