import BarrierStar

/-!
A hypothetical cheap product produces a noncoverable extension by two
base rows. Hence its five starting rows are distinct and cannot include
both references. This also handles repeated positions.
-/
namespace PairBarrier.Data
open Finset
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {L : Finset (Finset α)} {F I O : Finset α}

private theorem split_cost (small : 2*I.card+O.card ≤ 16*m) :
    ∃ G ∈ M.family, ∃ H ∈ M.family, ∀ x ∈ I, ∀ y ∈ O,
      (x ∉ G ∧ y ∉ G) ∨ (x ∉ H ∧ y ∉ H) := by
  obtain ⟨P,po,cp⟩ := exists_subset_card_eq (s:=O) (n:=O.card/2) (by omega)
  have := card_sdiff_of_subset po
  have := card_union_le I P
  have := card_union_le I (O \ P)
  obtain ⟨G,g,dg⟩ := M.choose (Z:=I ∪ P) (by omega)
  obtain ⟨H,h,dh⟩ := M.choose (Z:=I ∪ (O \ P)) (by omega)
  refine ⟨G,Or.inr (Or.inr g),H,Or.inr (Or.inr h),?_⟩
  intro x xi y yo
  by_cases yp : y ∈ P
  · exact Or.inl ⟨disjoint_right.mp dg (mem_union_left _ xi),
      disjoint_right.mp dg (mem_union_right _ yp)⟩
  exact Or.inr ⟨disjoint_right.mp dh (mem_union_left _ xi),
    disjoint_right.mp dh (mem_union_right _ (mem_sdiff.mpr ⟨yo,yp⟩))⟩

private theorem product_cost (small : I.card+O.card+min I.card O.card ≤ 16*m) :
    ∃ G ∈ M.family, ∃ H ∈ M.family, ∀ x ∈ I, ∀ y ∈ O,
      (x ∉ G ∧ y ∉ G) ∨ (x ∉ H ∧ y ∉ H) := by
  by_cases c : I.card ≤ O.card
  · exact M.split_cost (by omega)
  obtain ⟨G,g,H,h,p⟩ := M.split_cost (I:=O) (O:=I) (by omega)
  refine ⟨G,g,H,h,?_⟩
  intro x xi y yo
  exact (p y yo x xi).imp And.symm And.symm

theorem distinct (rows : (L : Set (Finset α)) ⊆ M.family) (size : L.card ≤ 5)
    (cut : ProductCut L F I O) (small : I.card+O.card+min I.card O.card ≤ 16*m) :
    L.card=5 ∧ ¬(M.A ∈ L ∧ M.B ∈ L) := by
  obtain ⟨G,g,H,h,p⟩ := M.product_cost small
  let J := insert G (insert H L)
  have sub : (J : Set (Finset α)) ⊆ M.family := by
    intro R r
    simp only [mem_coe,J,mem_insert] at r
    rcases r with rfl|rfl|v
    · exact g
    · exact h
    · exact rows v
  have ext : L ⊆ J := fun _ v => mem_insert_of_mem (mem_insert_of_mem v)
  have ng : G ∈ J := mem_insert_self _ _
  have nh : H ∈ J := mem_insert_of_mem (mem_insert_self _ _)
  have no : ¬ Covered J := by
    have ban (x y : α) (xf : x ∈ F) (cover : ∀ R ∈ J, x ∈ R ∨ y ∈ R) : False := by
      have c : ∀ R ∈ L, x ∈ R ∨ y ∈ R := fun _ v => cover _ (ext v)
      have ny : y ∉ F := fun yf => cut.independent x xf y yf c
      obtain ⟨xi,yo⟩ := cut.product x xf y ny c
      rcases p x xi y yo with a|b
      · exact (cover G ng).elim a.1 a.2
      · exact (cover H nh).elim b.1 b.2
    rintro ⟨x,y,c⟩
    rcases c F (ext cut.row) with xf|yf
    · exact ban x y xf c
    · exact ban y x yf (fun _ v => (c _ v).symm)
  have bound : J.card ≤ L.card+2 :=
    (card_insert_le G _).trans (Nat.add_le_add_right (card_insert_le H _) 1)
  have hi : 6<J.card := by
    by_contra! h
    exact no (M.six _ sub h)
  exact ⟨by omega,fun z => no (M.anchored sub (by omega) (ext z.1) (ext z.2))⟩

theorem no_pair (rows : (L : Set (Finset α)) ⊆ M.family)
    (single : ¬(M.A ∈ L ∧ M.B ∈ L)) :
    ∀ R ∈ L, ∀ S ∈ L, (R ∩ S).Nonempty := by
  intro R r S s
  have a : R ∈ M.family := rows r
  have b : S ∈ M.family := rows s
  rcases a with rfl|rfl|p
  · rcases b with rfl|rfl|p
    · simpa using M.ap
    · exact (single ⟨r,s⟩).elim
    · rw [inter_comm]
      exact M.meet p M.memA
  · rcases b with rfl|rfl|p
    · exact (single ⟨s,r⟩).elim
    · simpa using M.bp
    · rw [inter_comm]
      exact M.meet p M.memB
  exact M.meet p b

#print axioms distinct
#print axioms no_pair
end PairBarrier.Data
