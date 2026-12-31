import BaseArea

/-!
Two retained base positions at the boundary. If the two base rows
do not exhaust U, both contain an entire half and forbid no pairs
in X times Y. Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura Amplitud
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {F G Z : Finset α} {L : Finset (Finset α)}
variable {R : Lista α} {i j : Idx}

private theorem one_anchor (f : M.Base F) (g : M.Base G) (join : F ∪ G = M.U)
    (sub : (L : Set (Finset α)) ⊆ M.family) (size : L.card≤5) (a : M.A ∈ L) (b : M.B ∉ L) :
    Covered (insert F (insert G L)) := by
  have rows : ∀ H ∈ L.erase M.A, M.Base H := by
    intro H h
    obtain ⟨ne,l⟩ := mem_erase.mp h
    exact M.base_of (sub l) ne (by rintro rfl; exact b l)
  have lim : (L.erase M.A).card≤4 := by rw [card_erase_of_mem a]; omega
  obtain ⟨x,y,t,p,q,rest⟩ := M.complementary_cover f g join rows
    (show M.X ⊆ M.U from subset_union_left) (.inr ⟨M.cx,lim⟩)
  refine ⟨x,y,?_⟩
  intro H h
  rcases mem_insert.mp h with rfl|u
  · exact p
  rcases mem_insert.mp u with rfl|v
  · exact q
  by_cases eq : H=M.A
  · rw [eq]
    exact t.imp (mem_union_left _) (mem_union_left _)
  exact rest H (mem_erase.mpr ⟨eq,v⟩)

theorem complementary_pair (f : M.Base F) (g : M.Base G) (join : F ∪ G = M.U)
    (sub : (L : Set (Finset α)) ⊆ M.family) (size : L.card≤5) :
    Covered (insert F (insert G L)) := by
  by_cases a : M.A ∈ L
  · by_cases b : M.B ∈ L
    · have incl : (↑(insert F (insert G L)) : Set (Finset α)) ⊆ M.family := by
        intro H h
        rcases mem_insert.mp h with rfl|u
        · exact .inr (.inr f)
        rcases mem_insert.mp u with rfl|v
        · exact .inr (.inr g)
        exact sub v
      have := card_insert_le F (insert G L)
      have := card_insert_le G L
      exact M.anchored incl (by omega) (mem_insert_of_mem (mem_insert_of_mem a))
        (mem_insert_of_mem (mem_insert_of_mem b))
    exact M.one_anchor f g join sub size a b
  by_cases b : M.B ∈ L
  · exact M.swap.one_anchor (M.swap_base.mpr f) (M.swap_base.mpr g) (by rwa [swap_U])
      (by rwa [swap_family]) size b a
  have rows : ∀ H ∈ L, M.Base H := fun H h =>
    M.base_of (sub h) (by rintro rfl; exact a h) (by rintro rfl; exact b h)
  obtain ⟨x,y,_,p,q,rest⟩ := M.complementary_cover f g join rows
    (Subset.refl M.U) (.inl ⟨rfl,size⟩)
  refine ⟨x,y,?_⟩
  intro H h
  rcases mem_insert.mp h with rfl|u
  · exact p
  rcases mem_insert.mp u with rfl|v
  · exact q
  exact rest _ v

/-- This covers in particular the three-plus-one reference pattern. -/
theorem whole_half_pair (first : M.X ⊆ F ∨ M.Y ⊆ F) (second : M.X ⊆ G ∨ M.Y ⊆ G)
    (sub : (L : Set (Finset α)) ⊆ M.family) (size : L.card≤5) :
    Covered (insert F (insert G L)) := by
  by_contra no
  have miss : M.X ×ˢ M.Y ⊆ L.biUnion M.rect := by
    rintro ⟨x,y⟩ h
    obtain ⟨xx,yy⟩ := mem_product.mp h
    have deny : ¬ ∀ E ∈ L, x∈E ∨ y∈E := by
      intro cover
      apply no
      refine ⟨x,y,?_⟩
      intro H v
      rcases mem_insert.mp v with rfl|u
      · exact first.imp (fun q => q xx) (fun q => q yy)
      rcases mem_insert.mp u with rfl|w
      · exact second.imp (fun q => q xx) (fun q => q yy)
      exact cover H w
    push Not at deny
    obtain ⟨E,e,nx,ny⟩ := deny
    exact mem_biUnion.mpr ⟨E,e,mem_product.mpr ⟨mem_sdiff.mpr ⟨xx,nx⟩,mem_sdiff.mpr ⟨yy,ny⟩⟩⟩
  have lower := (card_le_card miss).trans card_biUnion_le
  rw [card_product,M.cx,M.cy] at lower
  have rest := sum_le_card_nsmul L (fun H => (M.rect H).card) (16*m*m)
    (fun _ f => M.area_cap (sub f))
  rw [Nat.nsmul_eq_mul] at rest
  have upper := lower.trans (rest.trans (Nat.mul_le_mul_right _ size))
  have pos := Nat.mul_pos M.pos M.pos
  nlinarith only [upper,pos]

#print axioms complementary_pair
#print axioms whole_half_pair
end PairBarrier.Data
