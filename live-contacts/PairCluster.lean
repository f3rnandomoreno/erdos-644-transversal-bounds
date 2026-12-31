import PairBranch
import Optimal
import Spreading

/-!
The veto of PairBranch lies inside a single row. The cluster construction
can therefore be run on the very same replies without changing the fixed
support A ∪ B. Research directed by Fernando Moreno Ruiz.
-/
namespace PairCluster
open Finset Cobertura Seis CrossTraces PairPayment PairBranch SplitVetos
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B D Z : Finset α} {k T r : ℕ}

def reserve (k T : ℕ) := min ((3*T-2*k)/6) ((37*T-27*k)/27)

/-- First fix both initial rows. The pair payment holds on the entire
reply family. Total contact and all six-row bounds hold in one subclass. -/
theorem together (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (a : A∈H) (b : B∈H) (far : (A ∩ B).card+T ≤ k)
    (budget : 2*k+6*r ≤ 3*T) (narrow : 27*(k+r) ≤ 37*T) :
    ∃ D ∈ H, ∃ Z ⊆ D, Z.card+r=T ∧ Uniform H A B Z k T r ∧
    ∃ K ⊆ Replies H Z, Resiste K (r/2+1) ∧
      (∀ F ∈ K, ∀ G ∈ K,
        5*T < 9*(F ∩ G).card ∧ 3*T < 2*k+2*(F ∩ G ∩ (A ∪ B)).card) ∧
      ∀ R : Lista α, (∀ i, R i ∈ K) →
        (∀ i, 25*T < 18*k+9*Contact.excess R i) ∧
        ((∀ x, (occ R x).card ≤ 4) → 25*T < 18*k+6*(quad R).card) := by
  obtain ⟨D,d,Z,zd,cz,cost⟩ := uniform hp hr un tk a b far budget
  obtain ⟨K,sub,res,pairs⟩ := Contact.Cluster.narrow hp hr un rank d zd (by omega) (by omega)
  refine ⟨D,d,Z,zd,cz,cost,K,sub,fun X h => res X (by omega),?_,?_⟩
  · intro F f G g
    exact ⟨pairs F f G g,(cost.2 F (sub f) G (sub g)).1⟩
  intro R rows
  have rk (i : Idx) := un _ (sub (rows i)).1
  exact ⟨fun i => (Contact.Cluster.each_position rk pairs rows i).2,
    fun cap => (Contact.Cluster.capped_list rk pairs rows cap).2⟩

/-- In particular, resistance strictly exceeds k/72 in the subclass
and k/36 before the cluster split. The numerical estimates are rounded
only after multiplying by the stated coefficients. -/
theorem every (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (a : A∈H) :
    ∃ B ∈ H, (A ∩ B).card+T ≤ k ∧ ∃ D ∈ H, ∃ Z ⊆ D,
      Z.card+reserve k T=T ∧ Resiste (Replies H Z) (k/36+1) ∧
      (∀ F ∈ Replies H Z, ∀ G ∈ Replies H Z, k < 8*(F ∩ G ∩ (A ∪ B)).card) ∧
      ∃ K ⊆ Replies H Z, Resiste K (k/72+1) ∧
        ∀ F ∈ K, ∀ G ∈ K,
          5*k < 12*(F ∩ G).card ∧ k < 8*(F ∩ G ∩ (A ∪ B)).card := by
  obtain ⟨B,b,far⟩ := Spreading.distant hr un tk a
  obtain ⟨D,d,Z,zd,cz,cost,K,sub,res,pairs,_⟩ :=
    together hp hr un rank tk a b far (r := reserve k T) (by unfold reserve; omega)
      (by unfold reserve; omega)
  have size : k/36 ≤ reserve k T := by unfold reserve; omega
  refine ⟨B,b,far,D,d,Z,zd,cz,fun X h => cost.1 X (by omega),?_,
    K,sub,fun X h => res X (by omega),?_⟩
  · intro F f G g
    have low := (cost.2 F f G g).1
    unfold share at low
    omega
  intro F f G g
  obtain ⟨total,local'⟩ := pairs F f G g
  exact ⟨by omega,by omega⟩

#print axioms together
#print axioms every
end PairCluster
