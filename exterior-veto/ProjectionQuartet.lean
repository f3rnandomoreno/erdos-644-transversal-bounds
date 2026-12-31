import ProjectionIteration

/-!
Prescribe a distant pair. The new fourth row has a simultaneous price
for its union and for its remaining contact with the initial intersection.
The separate empty-triple statement uses one more row.
-/
open Finset Cobertura
namespace ExteriorGrowth
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {A B Y I : Finset α} {k T L c t : ℕ}

private theorem choose (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (margin : 4*T = 3*k+L) (surplus : 2 ≤ L)
    (room : 23*L ≤ k) (iy : I ⊆ Y) (price : I.card + T + t = k)
    (yc : Y.card = k + T + c) (wide : L ≤ 2*c + k%2) (tc : t ≤ c) :
    ∃ D ∈ H, 5*L+2 ≤ 8*(c+(D \ Y).card)+3*(k%2) ∧
      2*L+2+3*(t+(I ∩ D).card) ≤ 8*(c+(D \ Y).card) := by
  by_cases large : 5*L+2 ≤ 8*c+3*(k%2)
  · obtain ⟨D,hd,dis⟩ := hr I (by omega)
    have h := disjoint_iff_inter_eq_empty.mp dis.symm
    rw [← card_eq_zero] at h
    exact ⟨D,hd,by omega,by omega⟩
  let v := min I.card (k-T-2*c)
  obtain ⟨Z,zi,cz⟩ := exists_subset_card_eq (s:=I) (n:=v) (min_le_left _ _)
  have zy := zi.trans iy
  have z : (Z \ Y).card = 0 := by rw [sdiff_eq_empty_iff_subset.mpr zy,card_empty]
  have fit : Z.card+T+2*c ≤ k ∧ 4*Z.card+31*c+9*L ≤ 2*k := by
    unfold v at *
    omega
  obtain ⟨D,hd,dis,out⟩ := escaping hp hr un yc.le margin surplus
    (Z:=Z) (by omega) ⟨by omega,by omega⟩
  have sub : I ∩ D ⊆ I \ Z := by
    intro x h
    exact mem_sdiff.mpr ⟨(mem_inter.mp h).1,disjoint_left.mp dis (mem_inter.mp h).2⟩
  have left := card_le_card sub
  rw [card_sdiff_of_subset zi,cz] at left
  unfold v at left
  exact ⟨D,hd,by omega,by omega⟩

theorem priced (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (margin : 4*T = 3*k+L) (surplus : 2 ≤ L)
    (room : 23*L ≤ k) (ha : A ∈ H) (hb : B ∈ H) (price : (A ∩ B).card + T + t = k) :
    ∃ C ∈ H, ∃ D ∈ H, 6*T ≤ k + 2*(A ∪ B ∪ C).card + k%2 ∧
      5*L+2 + 8*(k+T) ≤ 8*(A ∪ B ∪ C ∪ D).card + 3*(k%2) ∧
      2*L+2+3*(t+(A ∩ B ∩ D).card) + 8*(k+T) ≤ 8*(A ∪ B ∪ C ∪ D).card := by
  obtain ⟨C,hc,pay⟩ := SharpPair.wide hp hr un (by omega) (by omega) ha hb (by omega)
  let Y := A ∪ B ∪ C
  have ab := card_union_add_card_inter A B
  rw [un _ ha,un _ hb] at ab
  have abc := card_sdiff_add_card C (A ∪ B)
  rw [union_comm C] at abc
  let c := Y.card - (k+T)
  have size : Y.card = k+T+c := by unfold c Y; omega
  have wide : 6*T ≤ k + 2*Y.card + k%2 := by unfold Y; omega
  have tc : t ≤ c := by unfold c Y; omega
  have iy : A ∩ B ⊆ Y := inter_subset_left.trans (subset_union_left.trans subset_union_left)
  obtain ⟨D,hd,both,left⟩ := choose hp hr un margin surplus room iy price size (by omega) tc
  have last := card_sdiff_add_card D Y
  rw [union_comm D] at last
  refine ⟨C,hc,D,hd,wide,?_,?_⟩
  · change 5*L+2 + 8*(k+T) ≤ 8*(Y ∪ D).card + 3*(k%2)
    omega
  change 2*L+2+3*(t+(A ∩ B ∩ D).card) + 8*(k+T) ≤ 8*(Y ∪ D).card
  omega

theorem five (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (margin : 4*T = 3*k+L) (surplus : 2 ≤ L)
    (room : 40*L ≤ 2*k+31) (ha : A ∈ H) (hb : B ∈ H) (far : (A ∩ B).card + T ≤ k) :
    ∃ C ∈ H, ∃ D ∈ H, ∃ E ∈ H, Disjoint D (A ∩ B) ∧
      6*T ≤ k + 2*(A ∪ B ∪ C).card + k%2 ∧
      29*T+2 ≤ 6*k+9*(A ∪ B ∪ D ∪ C).card+3*(k%2) ∧
      44*T+5 ≤ 12*k+12*(A ∪ B ∪ D ∪ C ∪ E).card+3*(k%2) := by
  obtain ⟨D,hd,C,hc,miss,wide,four⟩ :=
    ExteriorPressure.quartet hp hr un (by omega) ha hb far
  let Y := A ∪ B ∪ D ∪ C
  have bound : 29*T+2 ≤ 6*k+9*Y.card+3*(k%2) := four
  obtain ⟨E,he,_,small,strict⟩ := step hp hr un margin surplus (Y:=Y)
    (Z:=∅) (by omega) (empty_subset _) (by rw [card_empty]; omega)
    (by rw [card_empty]; omega)
  refine ⟨C,hc,D,hd,E,he,miss,wide,four,?_⟩
  change 44*T+5 ≤ 12*k+12*(Y ∪ E).card+3*(k%2)
  unfold gap at small strict
  omega

#print axioms priced
#print axioms five
end ExteriorGrowth
