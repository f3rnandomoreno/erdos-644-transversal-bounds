import ProjectionProof
import ProjectionCorollaries

/-!
Direct consequences with the prescribed-intersection lemma supplied
internally. The veto may change after each new row.
-/
open Finset Cobertura
namespace ExteriorGrowth
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {A B Y Z : Finset α} {k T L c r : ℕ}

theorem escaping (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (ny : Y.card ≤ k+T+c)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L) (loss : c + (Z \ Y).card < L)
    (room : Z.card+2*(c+(Z \ Y).card)+T ≤ k ∧
      4*Z.card+31*(c+(Z \ Y).card)+9*L ≤ 2*k) :
    ∃ G ∈ H, Disjoint G Z ∧ L+1 ≤ c + (Z \ Y).card + 4*(G \ Y).card :=
  ExteriorReview.escaping ExteriorReview.prescribedPair hp hr un ny margin surplus loss room

theorem resistance_range (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (ny : Y.card ≤ k+T+c)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L) (loss : c + r < L)
    (room : 35*r+31*c+9*L ≤ 2*k) :
    Resiste {F | F ∈ H ∧ L+1 ≤ c + r + 4*(F \ Y).card} (r+1) :=
  ExteriorReview.resistance_range ExteriorReview.prescribedPair hp hr un ny margin surplus loss room

theorem internal (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (ny : Y.card ≤ k+T)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L)
    (room : 8*L ≤ k) (zy : Z ⊆ Y) (cost : Z.card + T ≤ k) :
    ∃ G ∈ H, Disjoint G Z ∧ L+1 ≤ 4*(G \ Y).card :=
  ExteriorReview.internal ExteriorReview.prescribedPair hp hr un ny margin surplus room zy cost

theorem support_after (hp : P7 H)
    (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L)
    (cost : Z.card+T+2*L ≤ k+2) (room : 4*Z.card+40*L ≤ 2*k+31)
    (inside : ∀ F ∈ H, Disjoint F Z → F ⊆ Y) :
    5*T ≤ 2*k+Y.card+(Z \ Y).card :=
  ExteriorReview.support_after ExteriorReview.prescribedPair hp hr un margin surplus cost room inside

theorem equal_threshold (hp : P7 H)
    (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k) (ny : Y.card ≤ k+T+c)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L) (small : c < L)
    (room : 8*L+12*c ≤ k) :
    Resiste {F | F ∈ H ∧ (L-c)/5 < (F \ Y).card} ((L-c)/5+1) :=
  ExteriorReview.equal_threshold ExteriorReview.prescribedPair hp hr un ny margin surplus small room

theorem third_threshold (hp : P7 H)
    (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k) (ny : Y.card ≤ k+T+c)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L) (small : c < L)
    (room : 31*L+29*c ≤ 3*k) :
    Resiste {F | F ∈ H ∧ L < c+6*(F \ Y).card} ((L-c)/3+1) :=
  ExteriorReview.third_threshold ExteriorReview.prescribedPair hp hr un ny margin surplus small room

def gap (k T L : ℕ) (Y : Finset α) := k + T + L - Y.card

theorem step (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (margin : 4*T = 3*k+L) (surplus : 2 ≤ L)
    (start : k + T ≤ Y.card) (zy : Z ⊆ Y)
    (cost : Z.card+T+2*L ≤ k+2) (room : 4*Z.card+40*L ≤ 2*k+31) :
    ∃ G ∈ H, Disjoint G Z ∧
      4*gap k T L (Y ∪ G) ≤ 3*gap k T L Y ∧
      (0 < gap k T L Y → 4*gap k T L (Y ∪ G) < 3*gap k T L Y) := by
  by_cases full : k+T+L ≤ Y.card
  · obtain ⟨G,hg,dis⟩ := hr Z (by omega)
    have := card_le_card (show Y ⊆ Y ∪ G from subset_union_left)
    exact ⟨G,hg,dis,by unfold gap; omega,by unfold gap; omega⟩
  have z : (Z \ Y).card = 0 := by rw [sdiff_eq_empty_iff_subset.mpr zy, card_empty]
  obtain ⟨G,hg,dis,pay⟩ := escaping hp hr un (Y:=Y) (c:=Y.card-(k+T)) (Z:=Z)
    (by omega) margin surplus (by omega) ⟨by omega,by omega⟩
  have n := card_sdiff_add_card G Y
  rw [union_comm G] at n
  exact ⟨G,hg,dis,by unfold gap; omega,by unfold gap; omega⟩

#print axioms escaping
#print axioms resistance_range
#print axioms internal
#print axioms support_after
#print axioms equal_threshold
#print axioms third_threshold
#print axioms step
end ExteriorGrowth
