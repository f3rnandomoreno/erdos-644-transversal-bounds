import TrimModel
import ModelContacts
import ModelPayment

/-!
The large contact class and the prescribed pair test survive at
every available budget on the same restricted family.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura
variable {α : Type*} [DecidableEq α] {s T T₀ r : ℕ} (M : Data α s)
variable {A B D S Z : Finset α}

theorem trim_contacts (good : M.Good Z T₀) (small : 3*T₀ < 23*s)
    (margin : 3*(10*s)+2 ≤ 4*T) (high : T≤T₀)
    (d : D∈M.trim Z) (sd : S⊆D) (size : S.card = (3*(10*s)+3)/4) :
    CommonBridge.Contacts (M.trim Z) S (10*s) T ((4*T-3*(10*s))/4) ∧
    ∀ R : Lista α, (∀ i, R i ∈ Contact.avoiding (M.trim Z) S) →
      10*s < 5*Contact.AllRows.load R := by
  have := M.pos
  exact support_contacts (H:=M.trim Z) (W:=M.W) (by rw [M.cw]; omega)
    (fun _ f => M.uniform f.1) (fun _ f => M.within f.1)
    (fun _ h => good.resist _ (by omega)) (by omega) (by omega) (by omega)
    (sd.trans (M.within d.1)) size

theorem trim_pair_result (good : M.Good Z T₀) (small : 3*T₀ < 23*s)
    (rank : 3*(10*s) ≤ 4*T) (high : T≤T₀) (radius : 9*r+5*(10*s) ≤ 7*T)
    (a : A∈M.trim Z) (b : B∈M.trim Z) (far : (A ∩ B).card+T ≤ 10*s) :
    ∀ D ∈ M.trim Z, (∃ S ⊆ D, S.card+r=T) ∧
      ∀ S ⊆ D, S.card+r=T → PairAll.Result (M.trim Z) A B S (10*s) T r := by
  intro D d
  have := M.pos
  exact support_result (H:=M.trim Z) (W:=M.W) (by rw [M.cw]; omega)
    (fun _ h => good.resist _ (by omega)) (fun _ f => M.uniform f.1)
    (fun _ f => M.within f.1) (by omega) rank (by omega) radius a b far d

#print axioms trim_contacts
#print axioms trim_pair_result
end PairBarrier.Data
