import MaskCost
import FixedReply
import JointFraction
import SevenReader

/-!
The critical six-veto budget in the very same example with q zero,
large transversal number, and simultaneous tests on all its frames.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura CrossTraces
variable {α : Type*} [DecidableEq α] {m T₀ : ℕ} (M : Data α m)
variable {W : Finset α}

def TestAt (W : Finset α) (B : ℕ) :=
  ∃ V : Lista α, (∀ i, V i ⊆ M.U ∧ (V i).card ≤ B) ∧ M.Forces W V ∧
    ∃ C : Lista α, ∀ i, M.Base (C i) ∧ C i ∈ M.trim W ∧ Disjoint (C i) (V i)

theorem exact_threshold (good : M.Good W T₀) (small : T₀ ≤ 8*m)
    (room : fixedPrice m ≤ T₀) (B : ℕ) :
    M.TestAt W B ↔ fixedPrice m ≤ B := by
  constructor
  · rintro ⟨V,cap,force,_⟩
    by_contra! h
    have cheap (i : Idx) : (V i).card ≤ B := (cap i).2
    have cross := M.necessary good small (fun i => (cheap i).trans (by omega)) force
    exact (not_le_of_gt h) (MaskParity.lower M.pos M.cx M.cy M.xy cheap cross)
  intro pay
  obtain ⟨V,cost,hit⟩ := M.balanced_masks
  let Z : Lista α := fun i => V i ∩ M.U
  have fit (i : Idx) : (Z i).card ≤ fixedPrice m :=
    (card_le_card inter_subset_left).trans (cost i)
  refine ⟨Z,fun i => ⟨inter_subset_right,(fit i).trans pay⟩,M.sufficient ?_,?_⟩
  · intro x hx y hy
    obtain ⟨i,u,v⟩ := hit x hx y hy
    exact ⟨i,mem_inter.mpr ⟨u,mem_union_left _ hx⟩,mem_inter.mpr ⟨v,hy⟩⟩
  have pos := M.pos
  have fill (i : Idx) : ∃ F, M.Base F ∧ F ∈ M.trim W ∧ Disjoint F (Z i) := by
    obtain ⟨F,b,f,_,d⟩ := M.trim_choose good.core good.size small ((fit i).trans room)
      (P:=∅) (empty_subset _) (by simp; omega)
    exact ⟨F,b,f,d⟩
  exact Classical.axiomOfChoice fill

theorem joint_threshold (n : ℕ) (large : 3≤n) :
    ∃ D : Data (Fin (20*(3*n))) (3*n), ∃ Z,
      D.Good Z (23*n-1) ∧ D.JointBarrier Z (23*n-1) ∧
      Number (D.trim Z) (23*n) ∧ P6 (D.trim Z) ∧ ¬ P7 (D.trim Z) ∧
      (∀ l, Retains (D.trim Z) l ↔ l<24*n) ∧
      (∀ l, RetainsCapped (D.trim Z) l ↔ l<24*n) ∧
      (∀ B, D.TestAt Z B ↔ fixedPrice (3*n) ≤ B) := by
  obtain ⟨D⟩ := data_exists (m:=3*n) (by omega)
  obtain ⟨Z,g⟩ := D.good_exists (T₀:=23*n-1) (by omega) (by omega)
  have joint := D.joint_barrier g (by omega)
  have size := joint.live.number
  rw [show 23*n-1+1 = 23*n by omega] at size
  refine ⟨D,Z,g,joint,size,joint.live.old.six,joint.live.not_seven,?_,?_,
    D.exact_threshold g (by omega) (feasible n large)⟩
  · intro l
    rw [(joint.sharp l).1]
    omega
  intro l
  rw [(joint.sharp l).2]
  omega

#print axioms exact_threshold
#print axioms joint_threshold
end PairBarrier.Data
