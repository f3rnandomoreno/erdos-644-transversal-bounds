import SharedBudget
import SharpPair

/-!
For any prescribed distant pair an empty triple can be retained
in a quartet of large union. There is no assumption on the six-row
minimum, so the estimate includes the zero case.
-/
open Finset Cobertura
namespace SharedTrace
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {A B C : Finset α} {k T : ℕ}

theorem extend (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (ha : A ∈ H) (hb : B ∈ H)
    (far : (A ∩ B).card + T ≤ k) (C : Finset α) :
    ∃ D ∈ H, Disjoint D (A ∩ B) ∧
      11 * T + 6 * (A ∪ B ∪ C).card ≤ 3 * k + 9 * (A ∪ B ∪ C ∪ D).card := by
  let Y := A ∪ B ∪ C
  have ab := card_union_add_card_inter A B
  rw [un _ ha, un _ hb] at ab
  have large : (A ∪ B).card ≤ Y.card := card_le_card subset_union_left
  have inner : A ∩ B ⊆ Y := inter_subset_left.trans (subset_union_left.trans subset_union_left)
  obtain ⟨D, hd, miss, bound⟩ :=
    witness hp hr un margin (c := Y.card - (k + T)) (Y := Y) (Z := A ∩ B) (by omega) (by omega)
  rw [sdiff_eq_empty_iff_subset.mpr inner, card_empty] at bound
  have size := card_sdiff_add_card D Y
  rw [union_comm D Y] at size
  refine ⟨D, hd, miss, ?_⟩
  change 11 * T + 6 * Y.card ≤ 3 * k + 9 * (Y ∪ D).card
  omega

theorem quartet (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (ha : A ∈ H) (hb : B ∈ H)
    (far : (A ∩ B).card + T ≤ k) :
    ∃ D ∈ H, ∃ C ∈ H, Disjoint D (A ∩ B) ∧
      6 * T ≤ k + 2 * (A ∪ B ∪ C).card + 1 ∧
      29 * T ≤ 6 * k + 9 * (A ∪ B ∪ D ∪ C).card + 3 := by
  obtain ⟨C, hc, bound⟩ :=
    SharpPair.wide hp hr un (by omega) (by omega) ha hb far
  have ab := card_union_add_card_inter A B
  rw [un _ ha, un _ hb] at ab
  have acc := card_sdiff_add_card C (A ∪ B)
  rw [union_comm C] at acc
  obtain ⟨D, hd, miss, total⟩ := extend hp hr un margin ha hb far C
  rw [union_right_comm (A ∪ B) C D] at total
  exact ⟨D, hd, C, hc, miss, by omega, by omega⟩

#print axioms extend
#print axioms quartet
end SharedTrace
