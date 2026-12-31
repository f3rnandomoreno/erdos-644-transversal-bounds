import TrimArea
import FiveModel

/-!
Pass from an uncovered extension containing one reference to five
omission masks. The two retained positions need not be distinct.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura FiveMasks
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {L : Finset (Finset α)} {F : Finset α} {R : Lista α}

private theorem side_total (f : M.Base F) :
    (M.X ∩ F).card + (M.Y ∩ F).card = 10*m := by
  have dis : Disjoint (M.X ∩ F) (M.Y ∩ F) :=
    (M.xy.mono_left inter_subset_left).mono_right inter_subset_left
  rw [← card_union_of_disjoint dis,← union_inter_distrib_right]
  exact (congrArg card (inter_eq_right.mpr f.1)).trans f.2

private theorem index_cost (f : M.Base F) (inL : F∈L) :
    (fiber M.X (index L) F).card + (fiber M.Y (index L) F).card = 8*m := by
  have t (V : Finset α) : fiber V (index L) F = V \ F := by
    ext x
    simp [fiber,index,inL]
  have dis : Disjoint (M.X \ F) (M.Y \ F) :=
    (M.xy.mono_left sdiff_subset).mono_right sdiff_subset
  rw [t,t,← card_union_of_disjoint dis,← union_sdiff_distrib]
  exact M.omitted f

private theorem both_miss (no : ¬ Covered (insert M.A (insert F L)))
    {x y : α} (xx : x ∈ M.X) (pair : x ∈ F ∨ y ∈ F) :
    (index L x ∩ index L y).Nonempty := by
  have bad : ¬ ∀ G ∈ L, x∈G ∨ y∈G := by
    intro h
    apply no
    refine ⟨x,y,?_⟩
    intro G g
    rcases mem_insert.mp g with rfl|g
    · exact .inl (mem_union_left _ xx)
    rcases mem_insert.mp g with rfl|g
    · exact pair
    exact h G g
  push Not at bad
  obtain ⟨G,gl,gx,gy⟩ := bad
  exact ⟨G,mem_inter.mpr ⟨mem_filter.mpr ⟨gl,gx⟩,mem_filter.mpr ⟨gl,gy⟩⟩⟩

abbrev WidthRule (α : Type*) [DecidableEq α] (m : ℕ) :=
  ∀ s : Scheme α (Finset α) m, s.U.card ≤ 8*m ∧ s.V.card ≤ 8*m

/-- An uncovered reference and base row would force both of the
base row's two traces to have cardinality at most 8m. -/
theorem high_A (rule : WidthRule α m) (f : M.Base F)
    (sub : (L : Set (Finset α)) ⊆ M.family) (small : L.card ≤ 5)
    (no : ¬ Covered (insert M.A (insert F L))) :
    (M.X ∩ F).card ≤ 8*m ∧ (M.Y ∩ F).card ≤ 8*m := by
  let J := insert M.A (insert F L)
  have incl : (J : Set (Finset α)) ⊆ M.family := by
    intro G g
    rcases mem_insert.mp g with rfl|g
    · exact M.memA
    rcases mem_insert.mp g with rfl|g
    · exact .inr (.inr f)
    exact sub g
  have upper : J.card ≤ L.card+2 := by
    have := card_insert_le M.A (insert F L)
    have := card_insert_le F L
    unfold J
    omega
  have many : 6 < J.card :=
    lt_of_not_ge (fun c => no (M.six J incl c))
  have bases (G : Finset α) (g : G ∈ L) : M.Base G := by
    apply M.base_of (sub g)
    · intro eq
      subst G
      have j : J = insert F L := insert_eq_of_mem (mem_insert_of_mem g)
      rw [j] at many
      have := card_insert_le F L
      omega
    · intro eq
      subst G
      exact no (M.anchored (L:=J) incl (by omega) (mem_insert_self _ _)
        (mem_insert_of_mem (mem_insert_of_mem g)))
  let s : Scheme α (Finset α) m :=
    { pos := M.pos
      I := L
      X := M.X
      Y := M.Y
      U := M.X ∩ F
      V := M.Y ∩ F
      p := index L
      q := index L
      five := by omega
      nx := M.cx
      ny := M.cy
      ux := inter_subset_left
      vy := inter_subset_left
      ten := M.side_total f
      pi := fun _ _ => filter_subset _ _
      qi := fun _ _ => filter_subset _ _
      cost := fun G g => M.index_cost (bases G g) g
      xx := fun _ xx _ u => M.both_miss no xx (.inr (mem_inter.mp u).2)
      xy := fun _ xx _ _ alt => M.both_miss no xx
        (alt.imp (fun h => (mem_inter.mp h).2) (fun h => (mem_inter.mp h).2)) }
  exact rule s

private theorem high_base (rule : WidthRule α m) (rows : ∀ i, R i ∈ M.family)
    (few : load R < 8*m) (i j : Idx) (bi : M.Base (R i)) (nj : ¬ M.Base (R j))
    (sub : (L : Set (Finset α)) ⊆ M.family) (small : L.card ≤ 5) :
    Covered (insert (R j) (insert (R i) L)) := by
  by_contra no
  have bound : (M.X ∩ R i).card ≤ 8*m ∧ (M.Y ∩ R i).card ≤ 8*m := by
    rcases rows j with a|b|g
    · rw [a] at no
      exact M.high_A rule bi sub small no
    · rw [b] at no
      have e := M.swap.high_A rule (M.swap_base.mpr bi) (L:=L)
        (by rwa [M.swap_family]) small no
      exact ⟨e.2,e.1⟩
    exact (nj g).elim
  have tot := M.side_total bi
  rcases M.narrow_side rows few bi with x|y <;> omega

/-- Up to but excluding load 8m the two-position test always succeeds. -/
theorem high_transfer (rule : WidthRule α m) (rows : ∀ i, R i ∈ M.family)
    (few : load R < 8*m) (i j : Idx)
    (sub : (L : Set (Finset α)) ⊆ M.family) (small : L.card ≤ 5) :
    Covered (insert (R i) (insert (R j) L)) := by
  have incl : (↑(insert (R i) (insert (R j) L)) : Set (Finset α)) ⊆ M.family := by
    intro F v
    rcases mem_insert.mp v with rfl|v
    · exact rows i
    rcases mem_insert.mp v with rfl|v
    · exact rows j
    exact sub v
  by_cases eq : R i = R j
  · apply M.six _ incl
    rw [eq,insert_idem]
    exact (card_insert_le _ _).trans (by omega)
  by_cases bi : M.Base (R i)
  · have ne : i≠j := fun e => eq (congrArg R e)
    have nj : ¬ M.Base (R j) := fun b => (not_lt_of_ge (M.two_base rows ne bi b)) few
    rw [insert_comm]
    exact M.high_base rule rows few i j bi nj sub small
  by_cases bj : M.Base (R j)
  · exact M.high_base rule rows few j i bj bi sub small
  apply M.anchored incl
  · have := card_insert_le (R i) (insert (R j) L)
    have := card_insert_le (R j) L
    omega
  all_goals
    simp only [mem_insert]
    have ri : R i=M.A ∨ R i=M.B := (rows i).imp_right (fun h => h.resolve_right bi)
    have rj : R j=M.A ∨ R j=M.B := (rows j).imp_right (fun h => h.resolve_right bj)
    grind

#print axioms high_A
#print axioms high_transfer
end PairBarrier.Data
