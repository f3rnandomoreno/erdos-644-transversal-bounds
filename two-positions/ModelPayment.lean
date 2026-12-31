import BarrierReader
import PairAll

/-!
Direct specialization to the full Lean statement of the prescribed-pair
bound in Live Contacts. Every admissible Z works and the whole class can
be retained. No assumption on seven rows is used.
-/
namespace PairBarrier
open Cobertura Seis Finset
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {W A B D Z : Finset α} {k T r m : ℕ}

theorem support_result (small : W.card ≤ 2*k) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (within : ∀ F ∈ H, F ⊆ W)
    (rank : 0<k) (low : 3*k ≤ 4*T) (high : T ≤ k) (radius : 9*r+5*k ≤ 7*T)
    (a : A∈H) (b : B∈H) (far : (A ∩ B).card+T ≤ k) (d : D∈H) :
    (∃ Z ⊆ D, Z.card+r=T) ∧
    ∀ Z ⊆ D, Z.card+r=T → PairAll.Result H A B Z k T r := by
  obtain ⟨⟨V,vd,vs⟩,per⟩ := prescribed small hr un within rank low high radius a b far d
  refine ⟨⟨V,vd,by omega⟩,?_⟩
  intro Z zd zs
  obtain ⟨res,all⟩ := per Z zd (by omega)
  have edges (F : Finset α) (f : F ∈ replies H Z) (G : Finset α)
      (g : G ∈ replies H Z) := (all F f G g).1
  refine ⟨res,?_,fun F f G g => (all F f G g).2.1⟩
  refine ⟨replies H Z,fun _ h => h,fun _ h => res _ (by omega),edges,?_⟩
  intro R rows
  have rk (i : Idx) := un (R i) (rows i).1
  exact ⟨fun i => (Contact.Cluster.each_position rk edges rows i).2,
    fun cap => (Contact.Cluster.capped_list rk edges rows cap).2⟩

theorem Data.pair_result (M : Data α m) (rank : 3*(10*m) ≤ 4*T)
    (high : T≤8*m) (radius : 9*r+5*(10*m) ≤ 7*T)
    (a : A ∈ M.family) (b : B ∈ M.family) (far : (A ∩ B).card+T ≤ 10*m) :
    ∀ D ∈ M.family, (∃ Z ⊆ D, Z.card+r=T) ∧
      ∀ Z ⊆ D, Z.card+r=T → PairAll.Result M.family A B Z (10*m) T r := by
  intro D d
  have := M.pos
  exact support_result (W:=M.W) (by rw [M.cw]; omega) (fun _ z => M.resistant _ (by omega))
    (fun _ f => M.uniform f) (fun _ f => M.within f) (by omega) rank (by omega)
    radius a b far d

#print axioms support_result
#print axioms Data.pair_result
end PairBarrier
