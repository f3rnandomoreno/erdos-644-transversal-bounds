import ExteriorWitness

/-!
The earlier balanced split of Spreading gives a complementary range
for the prescribed veto. It controls distinct points in a union.
-/
open Finset Cobertura
namespace ExteriorPressure
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {A L Y Z : Finset α} {T k c : ℕ}

/-- Two replies to the prescribed veto can be required to miss
opposite prescribed halves of the anchor. Count the new exterior
points of the pair only once and exclude the anchor from the count. -/
theorem split (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (ny : Y.card ≤ k + T + c)
    (cost : Z.card + (k + 1) / 2 ≤ T) (ha : A ∈ H)
    (la : L ⊆ A) (cl : L.card = (k + 1) / 2) :
    ∃ U ∈ H, ∃ V ∈ H, Disjoint U Z ∧ Disjoint V Z ∧
      Disjoint U L ∧ Disjoint V (A \ L) ∧
      2 * T < k + (k + 1) / 2 + c + (Z \ Y).card +
        (A \ (Y \ Z)).card + ((U ∪ V) \ (A ∪ Y)).card := by
  let S := Y \ Z
  let b := T - (Z.card + (k + 1) / 2)
  obtain ⟨J, sub, count⟩ := exists_subset_card_eq
    (s := S \ A) (n := min (S \ A).card b) (min_le_left _ _)
  have size := card_union_le Z J
  obtain ⟨U, hu, V, hv, ul, vl, ux, vx, wide⟩ :=
    Spreading.spread hp hr un margin ha la cl (X := Z ∪ J) (by unfold b at *; omega)
  obtain ⟨uz, uj⟩ := disjoint_union_right.mp ux
  obtain ⟨vz, vj⟩ := disjoint_union_right.mp vx
  refine ⟨U, hu, V, hv, uz, vz, ul, vl, ?_⟩
  have incl : A ∪ U ∪ V ⊆ A ∪ ((S \ A) \ J) ∪ ((U ∪ V) \ (A ∪ Y)) := by
    intro x h
    by_cases a : x ∈ A
    · exact mem_union_left _ (mem_union_left _ a)
    have uv : x ∈ U ∪ V := by
      simp only [mem_union, a, false_or] at h ⊢
      exact h
    by_cases y : x ∈ Y
    · have z := disjoint_left.mp (disjoint_union_left.mpr ⟨uz, vz⟩) uv
      have j := disjoint_left.mp (disjoint_union_left.mpr ⟨uj, vj⟩) uv
      exact mem_union_left _ (mem_union_right _
        (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨y, z⟩, a⟩, j⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨uv, by simp [a, y]⟩)
  have total := (card_le_card incl).trans (tresCard _ _ _)
  rw [card_sdiff_of_subset sub, un _ ha] at total
  have yes := card_sdiff_add_card_inter Y Z
  have zes := card_sdiff_add_card_inter Z Y
  rw [inter_comm Z Y] at zes
  have p := card_sdiff_add_card_inter A S
  have q := card_sdiff_add_card_inter S A
  rw [inter_comm S A] at q
  rw [un _ ha] at p
  unfold b S at *
  omega

/-- After any allowed veto, a residual empty triple must have a
large exterior union. The threshold is independent of internal vetoes. -/
theorem empty_triple (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (ny : Y.card ≤ k + T + c)
    (cost : Z.card + (k + 1) / 2 ≤ T) :
    ∃ A ∈ H, ∃ U ∈ H, ∃ V ∈ H, Disjoint (A ∪ U ∪ V) Z ∧ A ∩ U ∩ V = ∅ ∧
      2 * T < k + (k + 1) / 2 + c + (Z \ Y).card + ((A ∪ U ∪ V) \ Y).card := by
  obtain ⟨A, ha, az⟩ := hr Z (by omega)
  obtain ⟨L, la, cl⟩ := exists_subset_card_eq (s := A) (n := (k + 1) / 2)
    (by rw [un _ ha]; omega)
  obtain ⟨U, hu, V, hv, uz, vz, ul, vl, total⟩ := split hp hr un margin ny cost ha la cl
  refine ⟨A, ha, U, hu, V, hv, disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨az, uz⟩, vz⟩, ?_, ?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨ax, vx⟩ := mem_inter.mp hx
    obtain ⟨a, u⟩ := mem_inter.mp ax
    exact disjoint_left.mp vl vx (mem_sdiff.mpr ⟨a, disjoint_left.mp ul u⟩)
  · have eq : A \ (Y \ Z) = A \ Y := by
      ext x
      by_cases a : x ∈ A
      · have z := disjoint_left.mp az a
        simp [a, z]
      simp [a]
    have dis : Disjoint (A \ Y) ((U ∪ V) \ (A ∪ Y)) :=
      (show Disjoint ((U ∪ V) \ (A ∪ Y)) (A ∪ Y) from sdiff_disjoint).symm.mono_left
        (sdiff_subset.trans subset_union_left)
    have combine : A \ Y ∪ ((U ∪ V) \ (A ∪ Y)) = (A ∪ U ∪ V) \ Y := by
      ext x
      simp only [mem_sdiff, mem_union]
      grind
    rw [eq] at total
    rw [← combine, card_union_of_disjoint dis]
    omega

#print axioms split
#print axioms empty_triple
end ExteriorPressure
