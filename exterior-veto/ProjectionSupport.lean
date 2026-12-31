import ProjectionCorollaries
import ExteriorModel

/-!
A finite support bound without a condition on the **upper** size of T.
The last application is to the fixed-pair model of Plasma AI. The
six-veto estimate in the two-positions paper remains stronger when
a reference is retained for large scales.
-/
open Finset Cobertura ExteriorPressure
namespace ExteriorReview

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {Y Z : Finset α} {k T L c N : ℕ}

theorem zero_budget {v n : ℕ} (margin : 4*T = 3*k+L) (surplus : 2 ≤ L)
    (loss : c ≤ L) (size : k + (T-v) ≤ n) (cap : n ≤ k+(T-v)+c)
    (cost : v+2*c+T ≤ k) (small : 2*L+5*c+1 ≤ k)
    (price : k+41*c ≤ 4*(T-v)) :
    Criterion n k (n-k-(T-v)) (endpoint k T c 0) := by
  obtain ⟨depth, gap⟩ := boundary_space margin surplus
    (C := c) (e := 0) (by omega) cost small
  have len : n = k + (n-k-(T-v)) + (T-v) := by omega
  have rc : n-k-(T-v) ≤ c+0 := by omega
  let b := c+(k+c+3)/4-1
  have blo : k+c+4*(c+0) ≤ 4*b+4 := by unfold b; omega
  have bhi : 4*b ≤ k+c+4*(c+0) := by unfold b; omega
  exact four_budget len rc rfl price blo bhi depth
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 rc) _) gap)
    margin small (by omega)

theorem adjusted_budget (proj : ProjectInput α) (hp : P7 H)
    (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3*k+2 ≤ 4*T)
    (maxv : Z.card+T ≤ k)
    (ny : Y.card+(Z \ Y).card ≤ N)
    (room : 4*Z.card + 32*N ≤ 58*k+9)
    (cost : 5*Z.card+9*N ≤ 17*k+1)
    (inside : ∀ F ∈ H, Disjoint F Z → F ⊆ Y) :
    5*T ≤ 2*k+N := by
  let K := {F | F ∈ H ∧ Disjoint F Z}
  have sub : K ⊆ H := fun _ h => h.1
  have ht : Resiste K (T - Z.card + 1) := residual hr le_rfl (by omega)
  have su (F : Finset α) (hf : F ∈ K) : F ⊆ Y \ Z ∧ F.card = k := by
    refine ⟨?_, un F hf.1⟩
    intro x h
    exact mem_sdiff.mpr ⟨inside F hf.1 hf.2 h, disjoint_left.mp hf.2 h⟩
  have low := capacity ht su (by omega)
  have f := card_sdiff_add_card_inter Y Z
  have g := card_sdiff_add_card_inter Z Y
  rw [inter_comm Z Y] at g
  have lo : k+T ≤ N := by omega
  by_contra! no
  let D := 4*T-3*k
  let C := N-k-T
  have eq : 4*T=3*k+D ∧ 2 ≤ D := by unfold D; omega
  have has : k+T+C=N := by unfold C; omega
  have loss : C < D := by omega
  have cap : (Y \ Z).card ≤ k+(T-Z.card)+C := by omega
  have test := zero_budget eq.1 eq.2 loss.le low cap (by omega) (by omega) (by omega)
  have esc (F : Finset α) (hf : F ∈ K) : (F \ (Y \ Z)).card ≤ 0 := by
    rw [sdiff_eq_empty_iff_subset.mpr (su F hf).1, card_empty]
  have rt : Resiste (traces K (Y \ Z) (k-0)) (T-Z.card+1) :=
    ExteriorPressure.project ht (fun F f => un F (sub f)) esc
  have ru : ∀ U ∈ traces K (Y \ Z) (k-0), U ⊆ Y \ Z ∧ U.card = k :=
    fun U u => ⟨u.1, u.2.1⟩
  have pair := proj _ _ _ _ _ ru rt low test
  refine avoid_interval hp hr un sub ht esc cap (h := unitLoss C 0) ?_ ?_ ?_ ?_ ?_ pair
  all_goals simp only [endpoint, unitLoss]; split <;> omega

/-- No prescribed veto. Only N and k occur in the range condition. -/
theorem finite_support (proj : ProjectInput α) (hp : P7 H)
    (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3*k+2 ≤ 4*T)
    (ny : Y.card ≤ N) (room : 32*N ≤ 58*k+9)
    (inside : ∀ F ∈ H, F ⊆ Y) :
    5*T ≤ 2*k+N := by
  have tk := RankSharp.rank hp hr un
  exact adjusted_budget proj hp hr un margin (Z := ∅) (Y := Y)
    (by simp [tk]) (by simpa using ny) (by simpa using room)
    (by rw [card_empty]; omega) (fun F f _ => inside F f)

/-- For each P₇ subfamily of the Plasma AI fixed-pair model,
including those missing both references. -/
theorem pair_support (proj : ProjectInput α) {m : ℕ} (M : PairBarrier.Data α m)
    (sub : H ⊆ M.family) (hp : P7 H) (hr : Resiste H (T + 1)) :
    5*T ≤ 38*m := by
  have old := reference_bound M sub hp hr
  by_contra! no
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
  have := adjusted_budget proj hp hr un (Z := Z) (Y := M.U) (N := 18*m)
    (by omega) (by omega) (by rw [sdiff_eq_empty_iff_subset.mpr z, card_empty, M.cu]; omega)
    (by omega) (by omega) inside
  omega

#print axioms adjusted_budget
#print axioms finite_support
#print axioms pair_support
end ExteriorReview
