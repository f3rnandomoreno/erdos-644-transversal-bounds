import BarrierReader
import Partners

/-!
Prescribed balanced rows inside the complete base of the
fixed-disjoint-pair example of Plasma AI. Project led by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Cobertura CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {s T : ℕ} (M : Data α s)
variable {A B C D F I J S : Finset α}

/-- Two distinct rows not in the base are the opposite references. -/
theorem opposite_rows (a : A ∈ M.family) (d : D ∈ M.family) (ne : A ≠ D)
    (na : ¬ M.Base A) (nd : ¬ M.Base D) :
    Disjoint A D ∧ M.U ⊆ A ∪ D := by
  have sub : M.U ⊆ M.A ∪ M.B := union_subset_union subset_union_left subset_union_left
  rcases a with rfl|rfl|ba <;> rcases d with rfl|rfl|bd <;> try contradiction
  · exact ⟨M.sep,sub⟩
  exact ⟨M.sep.symm,by rw [union_comm]; exact sub⟩

/-- B includes all the allowed points of A in the base. This leaves
the entire part of the unvetoed base missed by B available to C. -/
theorem fill_base (margin : 3*(10*s)+2 ≤ 4*T) (small : 3*T < 23*s)
    (a : A ∈ M.family) (ia : I ⊆ A) (ci : I.card=5*s)
    (jd : J ⊆ D \ A) (cj : J.card=T-5*s) :
    ∃ B C, M.Base B ∧ M.Base C ∧ Disjoint B I ∧ Disjoint C (A \ I) ∧
      B ∪ C = M.U \ J ∧ A ∩ B ∩ C = ∅ ∧ J ⊆ D \ (A ∪ B ∪ C) ∧
      2*T < (A ∪ B ∪ C).card := by
  let V := M.U \ J
  have ka := M.uniform a
  have sa := card_sdiff_add_card_eq_card ia
  have cap := card_sdiff_add_card_inter M.U J
  have cap' := card_le_card (show M.U ∩ J ⊆ J from inter_subset_right)
  have size : 23*s ≤ V.card + T := by unfold V; rw [M.cu] at cap; omega
  have vu : V ⊆ M.U := sdiff_subset
  have top := card_le_card vu
  rw [M.cu] at top
  have aj : Disjoint A J := (sdiff_disjoint.mono_left jd).symm
  have sub : M.U ∩ (A \ I) ⊆ V \ I := by
    intro x h
    obtain ⟨xu,h'⟩ := mem_inter.mp h
    obtain ⟨xa,ni⟩ := mem_sdiff.mp h'
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xu,disjoint_left.mp aj xa⟩,ni⟩
  have lo := card_le_card (show M.U ∩ (A \ I) ⊆ A \ I from inter_subset_right)
  have w := card_sdiff_add_card_inter V I
  have w' := card_le_card (show V ∩ I ⊆ I from inter_subset_right)
  obtain ⟨B,ab,bv,kb⟩ := exists_subsuperset_card_eq (n := 10*s) sub (by omega) (by omega)
  have bv' : B ⊆ V := bv.trans sdiff_subset
  have dis := sdiff_disjoint.mono_left bv
  have rest : V \ B ⊆ V \ (A \ I) := by
    intro x h
    obtain ⟨xv,nb⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨xv,fun xai => nb (ab (mem_inter.mpr ⟨vu xv,xai⟩))⟩
  have space := card_sdiff_add_card_eq_card bv'
  have spare := card_sdiff_add_card_inter V (A \ I)
  have trim := card_le_card (show V ∩ (A \ I) ⊆ A \ I from inter_subset_right)
  obtain ⟨C,cc,cv,kc⟩ := exists_subsuperset_card_eq (n := 10*s) rest (by omega) (by omega)
  have cv' : C ⊆ V := cv.trans sdiff_subset
  have dis' := sdiff_disjoint.mono_left cv
  have join : B ∪ C = V := by
    refine Subset.antisymm (union_subset bv' cv') ?_
    intro x hx
    by_cases h : x ∈ B
    · exact mem_union_left _ h
    exact mem_union_right _ (cc (mem_sdiff.mpr ⟨hx,h⟩))
  have tri : A ∩ B ∩ C = ∅ := by
    refine disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr ?_)
    intro x h q
    obtain ⟨xa,xb⟩ := mem_inter.mp h
    exact disjoint_left.mp dis' q (mem_sdiff.mpr ⟨xa,disjoint_left.mp dis xb⟩)
  refine ⟨B,C,⟨bv'.trans vu,kb⟩,⟨cv'.trans vu,kc⟩,dis,dis',join,tri,?_,?_⟩
  · intro x xj
    obtain ⟨xd,na⟩ := mem_sdiff.mp (jd xj)
    rw [union_assoc,join]
    exact mem_sdiff.mpr ⟨xd,by simp [V,na,xj]⟩
  rw [union_assoc,join]
  have := card_le_card (show V ⊆ A ∪ V from subset_union_right)
  omega

/-- Even if the reply is a private reference, it misses at most
3s/2 points of the base outside D. If both are distinct references,
the missed set is empty. -/
theorem outside_loss (d : D ∈ M.family) (sd : S ⊆ D)
    (size : S.card=(3*(10*s)+3)/4) (f : F ∈ M.family) (fs : Disjoint F S) :
    2*((M.U \ D) \ F).card ≤ 3*s := by
  have kf := M.uniform f
  have kd := M.uniform d
  have sf := M.big f
  have ds := M.big d
  have pos := M.pos
  have piece := card_sdiff_add_card_inter D M.U
  rw [inter_comm D] at piece
  have miss := card_le_card (show S \ M.U ⊆ D \ M.U from sdiff_subset_sdiff sd (Subset.refl _))
  have rem := card_sdiff_add_card_inter S M.U
  rw [inter_comm S] at rem
  have use : M.U ∩ F ∪ (M.U ∩ S) ⊆ M.U :=
    union_subset inter_subset_left inter_subset_left
  have dis : Disjoint (M.U ∩ F) (M.U ∩ S) :=
    (fs.mono_left inter_subset_right).mono_right inter_subset_right
  have total := card_sdiff_add_card_eq_card use
  rw [card_union_of_disjoint dis,M.cu] at total
  have small : (M.U \ D) \ F ⊆ M.U \ (M.U ∩ F ∪ (M.U ∩ S)) := by
    intro x h
    have := @sd x
    simp only [mem_sdiff,mem_union,mem_inter] at h ⊢
    grind
  have count := card_le_card small
  by_cases bf : M.Base F
  · have full := congrArg card (show M.U ∩ F = F from inter_eq_right.mpr bf.1)
    omega
  by_cases bd : M.Base D
  · have full := congrArg card (show M.U ∩ S = S from inter_eq_right.mpr (sd.trans bd.1))
    omega
  have ne : F ≠ D := by
    rintro rfl
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact disjoint_left.mp fs (sd hx) hx
  have inc := (M.opposite_rows f d ne bf bd).2
  have eq : (M.U \ D) \ F = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro x hx
    obtain ⟨x',nf⟩ := mem_sdiff.mp hx
    obtain ⟨xu,nd⟩ := mem_sdiff.mp x'
    exact (mem_union.mp (inc xu)).elim nf nd
  rw [eq,card_empty]
  omega

#print axioms opposite_rows
#print axioms fill_base
#print axioms outside_loss
end PairBarrier.Data
