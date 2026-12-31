import DualProbes

namespace FractionalDual.Query
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {A B C D E F : Finset α}
variable {H : Set (Finset α)} {m T : ℕ}

theorem reply (hr : Resiste H (T+1)) (U W : Finset α) (cap : U.card ≤ T) :
    ∃ G ∈ H, Disjoint G U ∧ ((W ∩ G).card = 0 ∨ (W ∩ G).card + T ≤ W.card + U.card) := by
  obtain ⟨P,pu,pn⟩ := exists_subset_card_eq (s:=W) (n:=min W.card (T-U.card)) (min_le_left ..)
  obtain ⟨G,hg,dg⟩ := hr (U ∪ P) (by have := card_union_le U P; omega)
  obtain ⟨du,dp⟩ := disjoint_union_right.mp dg
  have sub : W ∩ G ⊆ W \ P := by
    intro x h
    obtain ⟨w,g⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨w,disjoint_left.mp dp g⟩
  have b := card_le_card sub
  rw [card_sdiff_of_subset pu] at b
  exact ⟨G,hg,du,by omega⟩

theorem firstSize (ex : Disjoint E (A ∩ C)) (em : Disjoint E (cross A C B D))
    (size : E.card ≤ 4*m) (be : 6*m < (B ∩ E).card + 2*(A ∩ C).card)
    (de : 6*m < (D ∩ E).card + 2*(A ∩ C).card) :
    (A ∩ E).card + (C ∩ E).card + 8*m < ((B ∩ D) ∩ E).card + 4*(A ∩ C).card := by
  have sep : Disjoint (A ∩ E) (C ∩ E) := by
    rw [disjoint_left]
    intro i hi hj
    exact disjoint_left.mp ex (mem_inter.mp hi).2
      (mem_inter.mpr ⟨(mem_inter.mp hi).1,(mem_inter.mp hj).1⟩)
  have cut : Disjoint ((A ∩ E) ∪ (C ∩ E)) ((B ∩ E) ∪ (D ∩ E)) := by
    rw [disjoint_left]
    intro i hi hj
    have d : i ∈ E → i ∉ cross A C B D := fun he => disjoint_left.mp em he
    simp only [cross,mem_inter,mem_union] at d hi hj
    grind
  have sub : ((A ∩ E) ∪ (C ∩ E)) ∪ ((B ∩ E) ∪ (D ∩ E)) ⊆ E := by
    intro i hi
    simp only [mem_inter,mem_union] at hi
    grind
  have bound := card_le_card sub
  rw [card_union_of_disjoint cut,card_union_of_disjoint sep] at bound
  have both : (B ∩ E) ∩ (D ∩ E) = (B ∩ D) ∩ E := by
    ext i
    simp only [mem_inter]
    grind
  have eq := card_union_add_card_inter (B ∩ E) (D ∩ E)
  rw [both] at eq
  omega

theorem Free.secondSize (L : Free A C B D E F) (size : F.card ≤ 4*m) :
    (C ∩ F).card + (A ∩ F).card + (E ∩ F).card ≤
      ((A ∩ C) ∩ F).card + 4*m + ((E ∩ F) ∩ C).card := by
  have sep : Disjoint (A ∩ F) (E ∩ F) := by
    rw [disjoint_left]
    intro i hi hj
    exact disjoint_left.mp L.FA (mem_inter.mp hi).2
      (mem_inter.mpr ⟨(mem_inter.mp hi).1,(mem_inter.mp hj).1⟩)
  have sub : (C ∩ F) ∪ ((A ∩ F) ∪ (E ∩ F)) ⊆ F := by
    intro i hi
    simp only [mem_inter,mem_union] at hi
    grind
  have common : (C ∩ F) ∩ ((A ∩ F) ∪ (E ∩ F)) ⊆ ((A ∩ C) ∩ F) ∪ ((E ∩ F) ∩ C) := by
    intro i hi
    simp only [mem_inter,mem_union] at hi ⊢
    grind
  have j := (card_le_card common).trans (card_union_le ..)
  have b := (card_le_card sub).trans size
  have eq := card_union_add_card_inter (C ∩ F) ((A ∩ F) ∪ (E ∩ F))
  rw [card_union_of_disjoint sep] at eq
  omega

theorem Free.limit (L : Free A C B D E F) :
    ((B ∩ D) ∩ F).card + ((B ∩ D) ∩ E).card ≤ (B ∩ D).card := by
  have sub : (B ∩ D) ∩ F ⊆ (B ∩ D) \ E := by
    intro i hi
    obtain ⟨bd,f⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨bd,fun e => disjoint_left.mp L.FK f (mem_inter.mpr ⟨bd,e⟩)⟩
  have x := card_le_card sub
  have y := card_sdiff_add_card_inter (B ∩ D) E
  omega

#print axioms reply
#print axioms firstSize
#print axioms Free.secondSize
end FractionalDual.Query
