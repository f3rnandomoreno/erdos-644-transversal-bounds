import ProjectionGrowth
import ProjectionSupport

/-!
The endpoint corollaries and the finite union through a prescribed pair
require no external hypothesis beyond the stated seven-row property.
-/
open Finset Cobertura
namespace ExteriorGrowth
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {A B Y Z : Finset α} {k T L c r N : ℕ}

theorem adjusted_budget (hp : P7 H)
    (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3*k+2 ≤ 4*T)
    (maxv : Z.card+T ≤ k)
    (ny : Y.card+(Z \ Y).card ≤ N)
    (room : 4*Z.card + 32*N ≤ 58*k+9)
    (cost : 5*Z.card+9*N ≤ 17*k+1)
    (inside : ∀ F ∈ H, Disjoint F Z → F ⊆ Y) :
    5*T ≤ 2*k+N :=
  ExteriorReview.adjusted_budget ExteriorReview.prescribedPair hp hr un margin maxv ny room cost inside

theorem finite_support (hp : P7 H)
    (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3*k+2 ≤ 4*T)
    (ny : Y.card ≤ N) (room : 32*N ≤ 58*k+9)
    (inside : ∀ F ∈ H, F ⊆ Y) :
    5*T ≤ 2*k+N :=
  ExteriorReview.finite_support ExteriorReview.prescribedPair hp hr un margin ny room inside

theorem pair_support {m : ℕ} (M : PairBarrier.Data α m)
    (sub : H ⊆ M.family) (hp : P7 H) (hr : Resiste H (T + 1)) :
    5*T ≤ 38*m :=
  ExteriorReview.pair_support ExteriorReview.prescribedPair M sub hp hr

/-- A finite family of replies to a fixed veto. The bound also follows
step by step against an adaptive adversary choosing admissible internal
vetoes. -/
theorem grow (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (margin : 4*T = 3*k+L) (surplus : 2 ≤ L)
    (start : k + T ≤ Y.card) (zy : Z ⊆ Y)
    (cost : Z.card+T+2*L ≤ k+2) (room : 4*Z.card+40*L ≤ 2*k+31) (j : ℕ) :
    ∃ V : Finset (Finset α), V.card ≤ j ∧ (∀ G ∈ V, G ∈ H ∧ Disjoint G Z) ∧
      4^j*gap k T L (Y ∪ V.biUnion id) ≤ 3^j*gap k T L Y := by
  induction j with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨V,vc,mem,old⟩ := ih
    let W := Y ∪ V.biUnion id
    have yw : Y ⊆ W := subset_union_left
    obtain ⟨G,hg,dis,price,_⟩ := step hp hr un margin surplus
      (start.trans (card_le_card yw)) (zy.trans yw) cost room
    refine ⟨insert G V,(card_insert_le G V).trans (by omega),?_,?_⟩
    · intro F hf
      rcases mem_insert.mp hf with rfl|h
      · exact ⟨hg,dis⟩
      exact mem F h
    have identity : Y ∪ (insert G V).biUnion id = W ∪ G := by
      ext x
      simp only [W,mem_union,mem_biUnion,mem_insert,id_eq]
      grind
    rw [identity,pow_succ,pow_succ]
    calc
      _ = 4^j*(4*gap k T L (W ∪ G)) := by ac_rfl
      _ ≤ 4^j*(3*gap k T L W) := Nat.mul_le_mul_left _ price
      _ = 3*(4^j*gap k T L W) := by ac_rfl
      _ ≤ 3*(3^j*gap k T L Y) := Nat.mul_le_mul_left _ old
      _ = _ := by ac_rfl

#print axioms adjusted_budget
#print axioms finite_support
#print axioms pair_support
#print axioms grow
end ExteriorGrowth
