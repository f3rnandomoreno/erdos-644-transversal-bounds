import ExteriorWitness

open Finset Cobertura
namespace ExteriorPressure
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
    {A W G Y : Finset α} {T t k e p n a b : ℕ}
variable {Z : Finset α}

/-- A support after deletion of exceptional rows. If their hitting set
is internal and small enough, their number is unrestricted. The estimate
has exactly the same constants as for a genuine support of size n. -/
theorem trimmed (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (ny : Y.card ≤ n) (zy : Z ⊆ Y) (zt : Z.card ≤ T) (small : 2 * Z.card + n + T ≤ 3 * k + 2)
    (inside : ∀ F ∈ H, Disjoint F Z → F ⊆ Y) :
    k + T ≤ n ∧ 11 * T ≤ 3 * (k + n) + 2 ∧
      (3 * k + 2 ≤ 4 * T → 11 * T ≤ 3 * (k + n)) := by
  have length : k + T ≤ n := by
    have tk := RankSharp.rank hp hr un
    by_cases kt : Y.card < T
    · obtain ⟨F, hf, d⟩ := hr Y (by omega)
      have sub := inside F hf (d.mono_right zy)
      have cf := card_le_card sub
      rw [un _ hf] at cf
      omega
    obtain ⟨S, zs, sy, cs⟩ := exists_subsuperset_card_eq zy zt (by omega)
    obtain ⟨F, hf, d⟩ := hr S (by omega)
    have sub := inside F hf (d.mono_right zs)
    have le := card_le_card (union_subset sub sy)
    rw [card_union_of_disjoint d, un _ hf] at le
    omega
  have strong : 3 * k + 2 ≤ 4 * T → 11 * T ≤ 3 * (k + n) := by
    intro margin
    by_contra! h
    obtain ⟨F, hf, d, p⟩ := witness_free hp hr un margin (Y := Y) (Z := Z)
      (c := n - (k + T)) (by omega)
      (by rw [sdiff_eq_empty_iff_subset.mpr zy, card_empty]; omega)
    rw [sdiff_eq_empty_iff_subset.mpr (inside F hf d), card_empty,
      sdiff_eq_empty_iff_subset.mpr zy, card_empty] at p
    omega
  exact ⟨length, by omega, strong⟩

/-- A version allowing a small positive exterior after deleting rows. -/
theorem almost_trimmed (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (ny : Y.card ≤ n) (length : k + T ≤ n)
    (zy : Z ⊆ Y) (small : 2 * Z.card + n + T ≤ 3 * k + 2) (margin : 3 * k + 2 ≤ 4 * T)
    (inside : ∀ F ∈ H, Disjoint F Z → (F \ Y).card ≤ e) :
    11 * T ≤ 3 * (k + n) + 9 * e := by
  obtain ⟨G, hg, dis, wide⟩ := witness_free hp hr un margin (Y := Y) (Z := Z)
    (c := n - (k + T)) (by omega)
    (by rw [sdiff_eq_empty_iff_subset.mpr zy, card_empty]; omega)
  rw [sdiff_eq_empty_iff_subset.mpr zy, card_empty] at wide
  have := inside G hg dis
  omega

/-- For a distant pair at excess c, the new bound continues to force
escape in part of the range where the centred pair test is vacuous. -/
theorem pair_width (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (ha : A ∈ H) (hw : W ∈ H) (far : (A ∩ W).card + T ≤ k)
    (margin : 3 * k + 2 ≤ 4 * T) :
    ∃ G ∈ H, 11 * T ≤ 3 * k + 3 * (A ∪ W).card + 8 * (G \ (A ∪ W)).card := by
  have eq := card_union_add_card_inter A W
  rw [un _ ha, un _ hw] at eq
  have h := resistant_escape hp hr un margin (Y := A ∪ W)
    (c := k - T - (A ∩ W).card) (by omega) ha subset_union_left (r := 0) (by omega)
  obtain ⟨G, ⟨hg, g⟩, _⟩ := h ∅ (by simp)
  exact ⟨G, hg, by omega⟩

#print axioms trimmed
#print axioms almost_trimmed
#print axioms pair_width
end ExteriorPressure
