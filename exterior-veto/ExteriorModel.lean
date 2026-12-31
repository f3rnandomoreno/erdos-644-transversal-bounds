import ExteriorExample
import BarrierModel

open Finset Cobertura
namespace ExteriorPressure
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
    {A W G Y : Finset α} {T t k e p n a b : ℕ}

/-- Every P7 subfamily of the two-reference construction of Plasma AI
obeys this bound. Both references are removed by two vetoes internal
to the base ground set. Neither the designated trimming set nor the
explicit seven-row obstruction is needed. -/
theorem reference_bound {m : ℕ} (M : PairBarrier.Data α m) (sub : H ⊆ M.family)
    (hp : P7 H) (hr : Resiste H (T + 1)) : 11 * T ≤ 84 * m := by
  by_contra! h
  have pos := M.pos
  have cx := M.cx
  have cy := M.cy
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < M.X.card by omega)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < M.Y.card by omega)
  let Z : Finset α := {x, y}
  have z : Z ⊆ M.U := insert_subset (mem_union_left _ hx)
    (singleton_subset_iff.mpr (mem_union_right _ hy))
  have cz : Z.card ≤ 2 := by
    have := card_insert_le x {y}
    rw [card_singleton] at this
    exact this
  have inside (F : Finset α) (hf : F ∈ H) (dis : Disjoint F Z) : F ⊆ M.U := by
    rcases sub hf with rfl | rfl | base
    · exact (disjoint_left.mp dis (mem_union_left _ hx) (mem_insert_self _ _)).elim
    · exact (disjoint_left.mp dis (mem_union_left _ hy)
        (mem_insert_of_mem (mem_singleton_self _))).elim
    exact base.1
  have un : ∀ F ∈ H, F.card = 10 * m := fun _ f => M.uniform (sub f)
  have tk := RankSharp.rank hp hr un
  have out := trimmed hp hr un M.cu.le z (by omega) (by omega) inside
  omega

/-- At scale 30n the simultaneous model fails for structural reasons
as soon as n ≥ 12, for every subfamily with the requisite resistance. -/
theorem no_reference {m : ℕ} (M : PairBarrier.Data α (3 * m)) (large : 12 ≤ m)
    (sub : H ⊆ M.family) (hr : Resiste H (23 * m - 1 + 1)) : ¬ P7 H := by
  intro hp
  have := reference_bound M sub hp hr
  omega

#print axioms reference_bound
#print axioms no_reference
end ExteriorPressure
