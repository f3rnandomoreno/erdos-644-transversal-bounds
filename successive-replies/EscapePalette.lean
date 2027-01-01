import EscapeClusters

/-!
A separation family specified by its core and exterior sets. The
extension rules are explicitly local. No seven-row hypothesis is imposed.
Research directed by Fernando Moreno Ruiz.
-/
namespace Escape
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ}

def Valid (m : ℕ) (U : Finset α) (A : Lista α) (S : Finset α) :=
  (S ⊆ U ∧ S.card=108*m ∧ ∀ i, ¬A i ⊆ S) ∨ ∃ i, S=A i

structure Palette (α : Type*) [DecidableEq α] (m : ℕ) where
  pos : 0 < m
  U : Finset α
  A : Lista α
  petal : Finset α → Finset α
  size : U.card=200*m
  incl : ∀ i, A i ⊆ U
  half : ∀ i, (A i).card=100*m
  dist : ∀ i j, i ≠ j → (A i ∪ A j).card=160*m
  degree : ∀ x, (occ A x).card ≤ 3
  dis : ∀ S, Valid m U A S → Disjoint (petal S) U
  total : ∀ S, Valid m U A S → (petal S).card + S.card=120*m
  six : ∀ i j, i ≠ j → Disjoint (petal (A i)) (petal (A j))
  swap : ∀ R ⊆ U, R.card+1=108*m → ∀ i ∈ U \ R, ∀ j ∈ U \ R, i ≠ j →
    Disjoint (petal (insert i R)) (petal (insert j R))
  tags : ∀ S, Valid m U A S → ∃ E : Finset α, E.card ≤ 2 ∧
    ∀ B, Valid m U A B → ¬ Disjoint (petal S) (petal B) → ¬ Disjoint B E

namespace Palette

variable (P : Palette α m) {S V Z Y : Finset α}

def H : Set (Finset α) := {F | ∃ S, Valid m P.U P.A S ∧ F=S ∪ P.petal S}
def special : Lista α := fun i => P.A i ∪ P.petal (P.A i)

theorem basic (h : Valid m P.U P.A S) : S ⊆ P.U ∧ 100*m ≤ S.card ∧ S.card ≤ 108*m := by
  rcases h with ⟨inc,cs,_⟩|⟨i,rfl⟩
  · exact ⟨inc,by omega,by omega⟩
  exact ⟨P.incl i,(P.half i).ge,by rw [P.half i]; omega⟩

theorem uniform : ∀ F ∈ P.H, F.card=120*m := by
  rintro _ ⟨S,h,rfl⟩
  rw [card_union_of_disjoint ((P.dis S h).mono_right (P.basic h).1).symm]
  have := P.total S h
  omega

theorem intersecting : ∀ F ∈ P.H, ∀ G ∈ P.H, (F ∩ G).Nonempty := by
  rintro _ ⟨S,h,rfl⟩ _ ⟨V,l,rfl⟩
  suffices (S ∩ V).Nonempty from this.mono (inter_subset_inter subset_union_left subset_union_left)
  have size := P.size
  have pos := P.pos
  have a := (P.basic h).2.1
  have b := (P.basic l).2.1
  have count := card_le_card (union_subset (P.basic h).1 (P.basic l).1)
  have val := card_union_add_card_inter S V
  apply card_pos.mp
  rcases h with h|⟨i,rfl⟩
  · have := h.2.1
    omega
  rcases l with l|⟨j,rfl⟩
  · have := l.2.1
    omega
  by_cases ij : i=j
  · subst j
    rw [inter_self]
    omega
  have := P.dist i j ij
  omega

theorem sixRows : ∀ i, P.special i ∈ P.H :=
  fun i => ⟨P.A i,.inr ⟨i,rfl⟩,rfl⟩

theorem low (x : α) : (occ P.special x).card ≤ 3 := by
  by_cases h : x ∈ P.U
  · apply (card_le_card (t:=occ P.A x) ?_).trans (P.degree x)
    intro i hi
    have q := mem_union.mp (mem_occ.mp hi)
    exact mem_occ.mpr (q.resolve_right (fun g =>
      disjoint_left.mp (P.dis _ (.inr ⟨i,rfl⟩)) g h))
  suffices (occ P.special x).card ≤ 1 by omega
  apply card_le_one.mpr
  intro i hi j hj
  by_contra ne
  have pi := (mem_union.mp (mem_occ.mp hi)).resolve_left (fun g => h (P.incl i g))
  have pj := (mem_union.mp (mem_occ.mp hj)).resolve_left (fun g => h (P.incl j g))
  exact disjoint_left.mp (P.six i j ne) pi pj

theorem minimum : Minima P.H P.special ∧ (quad P.special).card=0 := by
  have eq : quad P.special=∅ := by
    ext x
    have := P.low x
    simp only [es_quad,notMem_empty,iff_false]
    omega
  have zero : (quad P.special).card=0 := by simp [eq]
  exact ⟨⟨⟨P.sixRows,fun x => (P.low x).trans (by omega)⟩,fun _ _ => by omega⟩,zero⟩

/-- After one deletion there is a cover of size 92m. -/
theorem critical : ∀ F ∈ P.H, ∃ Z : Finset α, Z.card=92*m ∧ Disjoint F Z ∧
    ∀ G ∈ P.H, Disjoint G Z → G=F := by
  rintro _ ⟨S,h,rfl⟩
  have pos := P.pos
  have len := P.size
  obtain ⟨W,sw,wu,cw⟩ := exists_subsuperset_card_eq (n:=108*m)
    (P.basic h).1 (P.basic h).2.2 (by omega)
  refine ⟨P.U \ W,by rw [card_sdiff_of_subset wu]; omega,?_,?_⟩
  · exact disjoint_union_left.mpr ⟨sdiff_disjoint.symm.mono_left sw,
      (P.dis _ h).mono_right sdiff_subset⟩
  rintro _ ⟨V,g,rfl⟩ d
  have vw : V ⊆ W := by
    intro x xv
    by_contra out
    exact disjoint_left.mp d (mem_union_left _ xv)
      (mem_sdiff.mpr ⟨(P.basic g).1 xv,out⟩)
  suffices V=S by rw [this]
  rcases h with h|⟨i,rfl⟩
  · have eq := eq_of_subset_of_card_le sw (by rw [cw,h.2.1])
    rw [← eq] at vw
    rcases g with g|⟨j,rfl⟩
    · exact eq_of_subset_of_card_le vw (by rw [h.2.1,g.2.1])
    exact False.elim (h.2.2 j vw)
  rcases g with g|⟨j,rfl⟩
  · have eq := eq_of_subset_of_card_le vw (by rw [cw,g.2.1])
    rw [← eq] at sw
    exact False.elim (g.2.2 i sw)
  by_cases ij : i=j
  · rw [ij]
  have := card_le_card (union_subset sw vw)
  rw [P.dist i j ij] at this
  omega

theorem cheap (uy : P.U ⊆ Y) : Local P.H Y ∅ 2 0 := by
  rintro _ ⟨S,h,rfl⟩ _
  obtain ⟨E,sz,cover⟩ := P.tags S h
  refine ⟨E,sz,?_⟩
  rintro _ ⟨B,hb,rfl⟩ d
  have db := (disjoint_union_left.mp d).1
  have none : Disjoint (P.petal S) (P.petal B) := by
    by_contra n
    exact cover B hb n db
  have sub : (S ∪ P.petal S) ∩ (B ∪ P.petal B) ⊆ Y := by
    intro x hx
    obtain ⟨xs,xb⟩ := mem_inter.mp hx
    rcases mem_union.mp xs with s|s
    · exact uy ((P.basic h).1 s)
    rcases mem_union.mp xb with b|b
    · exact uy ((P.basic hb).1 b)
    exact False.elim (disjoint_left.mp none s b)
  rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty]

#print axioms intersecting
#print axioms minimum
#print axioms critical
#print axioms cheap
end Palette
end Escape
