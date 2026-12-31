import SevenMixed
import BaseCount

/-!
Structure of a failing test at load at most 8m. The upper bound
already forces equality, the two complementary base positions, and
two copies of each reference. This uses the two-base result BaseCount.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Seis Cobertura Amplitud Finset
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {R : Lista α} {i j : Idx} {F D : Finset α} {L : Finset (Finset α)}

structure AtEight (R : Lista α) (i j : Idx) : Prop where
  ne : i≠j
  first : M.Base (R i)
  second : M.Base (R j)
  rest : ∀ l, i≠l → j≠l → R l=M.A ∨ R l=M.B
  left : (copies R M.A).card=2
  right : (copies R M.B).card=2
  full : R i ∪ R j=M.U
  pay : load R=8*m
  short : Corta M.family R
  shared : quad R=R i ∩ R j
  count : (quad R).card=2*m

private theorem ref_exclusion (f : M.Base F) : F ≠ M.A ∧ F ≠ M.B := by
  constructor
  · intro eq
    obtain ⟨x,h⟩ := M.meet f M.memB
    rw [eq] at h
    exact disjoint_left.mp M.sep (mem_inter.mp h).1 (mem_inter.mp h).2
  intro eq
  obtain ⟨x,h⟩ := M.meet f M.memA
  rw [eq] at h
  exact disjoint_left.mp M.sep (mem_inter.mp h).2 (mem_inter.mp h).1

private theorem incidence_shape (ij : i≠j)
    (a : M.Base (R i)) (b : M.Base (R j))
    (rest : ∀ l, i≠l → j≠l → R l=M.A ∨ R l=M.B)
    (left : (copies R M.A).card=2) (right : (copies R M.B).card=2)
    (x : α) : (occ R x).card ≤ 4 ∧ ((occ R x).card=4 ↔ x∈R i ∩ R j) := by
  let I : Finset Idx := {i,j}
  have n : I.card=2 := by simp [I,ij]
  have atMost : (occ R x ∩ I).card ≤ 2 := (card_le_card inter_subset_right).trans_eq n
  have full : (occ R x ∩ I).card=2 ↔ x∈R i ∩ R j := by
    have e : (occ R x ∩ I).card=2 ↔ I ⊆ occ R x := by
      constructor
      · intro p
        have eq := eq_of_subset_of_card_le (show occ R x ∩ I ⊆ I from inter_subset_right)
          (by omega)
        exact inter_eq_right.mp eq
      intro h
      rw [inter_eq_right.mpr h,n]
    rw [e]
    simp only [I,insert_subset_iff,singleton_subset_iff,mem_occ,mem_inter]
  have k := card_sdiff_add_card_inter (occ R x) I
  have excl := M.ref_exclusion a
  have excl' := M.ref_exclusion b
  have rem (l : Idx) (h : l∈occ R x \ I) : x∈R l ∧ (R l=M.A ∨ R l=M.B) := by
    obtain ⟨e,z⟩ := mem_sdiff.mp h
    simp only [I,mem_insert,mem_singleton,not_or] at z
    exact ⟨mem_occ.mp e,rest l (Ne.symm z.1) (Ne.symm z.2)⟩
  have count (D E : Finset α) (xd : x∈D) (xe : x∉E)
      (alt : D=M.A ∧ E=M.B ∨ D=M.B ∧ E=M.A) :
      (occ R x \ I).card=2 := by
    have eq : occ R x \ I = copies R D := by
      ext l
      constructor
      · intro h
        obtain ⟨v,u⟩ := rem l h
        exact mem_filter.mpr ⟨mem_univ _,by grind⟩
      intro h
      have d := (mem_filter.mp h).2
      refine mem_sdiff.mpr ⟨mem_occ.mpr (by rw [d]; exact xd),?_⟩
      simp only [I,mem_insert,mem_singleton]
      grind
    rw [eq]
    grind
  rw [← full]
  by_cases xa : x∈M.A
  · have := count M.A M.B xa (disjoint_left.mp M.sep xa) (.inl ⟨rfl,rfl⟩)
    omega
  by_cases xb : x∈M.B
  · have := count M.B M.A xb xa (.inr ⟨rfl,rfl⟩)
    omega
  have empty : occ R x \ I=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro l h
    obtain ⟨v,u⟩ := rem l h
    grind
  have notin : x∉R i := by
    intro h
    rcases mem_union.mp (a.1 h) with l|r
    · exact xa (mem_union_left _ l)
    exact xb (mem_union_left _ r)
  have := show x∉R i ∩ R j from fun h => notin (mem_inter.mp h).1
  have ne := mt full.mp this
  rw [empty,card_empty] at k
  exact ⟨by omega,iff_of_false (by omega) ne⟩

private theorem ref_count (ij : i≠j)
    (a : M.Base (R i)) (b : M.Base (R j))
    (rest : ∀ l, i≠l → j≠l → R l=M.A ∨ R l=M.B)
    (deg : ∀ x∈M.U, 3 ≤ (occ R x).card)
    (nx : ¬ M.X ⊆ R i) (ny : ¬ M.Y ⊆ R i) :
    (copies R M.A).card=2 ∧ (copies R M.B).card=2 := by
  let I : Finset Idx := {i,j}
  have n : I.card=2 := by simp [I,ij]
  have ex := M.ref_exclusion a
  have ex' := M.ref_exclusion b
  have le : copies R M.A ∪ copies R M.B ⊆ univ \ I := by
    intro l h
    simp only [copies,mem_union,mem_filter,mem_univ,true_and] at h
    simp only [I,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton]
    grind
  have sep : Disjoint (copies R M.A) (copies R M.B) := by
    refine disjoint_left.mpr ?_
    intro l h t
    exact M.ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp t).2)
  have hi := card_le_card le
  rw [card_union_of_disjoint sep,card_sdiff_of_subset (subset_univ _),n,seis] at hi
  obtain ⟨x,xp,xf⟩ := not_subset.mp nx
  obtain ⟨y,yp,yf⟩ := not_subset.mp ny
  have xa : x ∈ M.A := mem_union_left _ xp
  have yb : y ∈ M.B := mem_union_left _ yp
  have lx : occ R x ⊆ insert j (copies R M.A) := by
    intro l h
    have h' := mem_occ.mp h
    by_cases jl : j=l
    · exact mem_insert.mpr (.inl jl.symm)
    have il : i≠l := fun p => xf (p.symm ▸ h')
    refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ l,(rest l il jl).resolve_right ?_⟩)
    intro e
    rw [e] at h'
    exact disjoint_left.mp M.sep xa h'
  have ly : occ R y ⊆ insert j (copies R M.B) := by
    intro l h
    have h' := mem_occ.mp h
    by_cases jl : j=l
    · exact mem_insert.mpr (.inl jl.symm)
    have il : i≠l := fun p => yf (p.symm ▸ h')
    refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ l,(rest l il jl).resolve_left ?_⟩)
    intro e
    rw [e] at h'
    exact disjoint_left.mp M.sep h' yb
  have := (deg x (mem_union_left _ xp)).trans ((card_le_card lx).trans (card_insert_le _ _))
  have := (deg y (mem_union_right _ yp)).trans ((card_le_card ly).trans (card_insert_le _ _))
  omega

theorem at_eight (rows : ∀ l, R l ∈ M.family)
    (low : load R ≤ 8*m) (ij : i≠j) (a : M.Base (R i)) (b : M.Base (R j))
    (width : 3*m ≤ (M.X ∩ R i).card ∧ 3*m ≤ (M.Y ∩ R i).card) :
    M.AtEight R i j := by
  have total : (M.X ∩ R i).card + (M.Y ∩ R i).card = 10*m := by
    have d : Disjoint (M.X ∩ R i) (M.Y ∩ R i) :=
      (M.xy.mono_left inter_subset_left).mono_right inter_subset_left
    rw [← card_union_of_disjoint d,← union_inter_distrib_right]
    exact (congrArg card (inter_eq_right.mpr a.1)).trans a.2
  have := M.pos
  have nx : ¬ M.X ⊆ R i := by
    intro h
    rw [inter_eq_left.mpr h,M.cx] at total
    omega
  have ny : ¬ M.Y ⊆ R i := by
    intro h
    rw [inter_eq_left.mpr h,M.cy] at total
    omega
  obtain ⟨deg,no⟩ := M.tight_positions rows low ij a b
  have rest (l : Idx) (il : i≠l) (jl : j≠l) : R l=M.A ∨ R l=M.B :=
    (rows l).imp_right (fun v => v.resolve_right (no l il jl))
  obtain ⟨left,right⟩ := M.ref_count ij a b rest deg nx ny
  have join : R i ∪ R j=M.U := by
    rcases M.two_base_shape rows low ij a b with full|h|h
    · exact full
    · exact (nx h.1).elim
    exact (ny h.1).elim
  have pay := le_antisymm low (M.two_base rows ij a b)
  have shape := M.incidence_shape ij a b rest left right
  have eq : quad R=R i ∩ R j := by
    ext x
    rw [es_quad]
    exact (shape x).2
  have size := card_union_add_card_inter (R i) (R j)
  rw [join,M.cu,a.2,b.2] at size
  exact ⟨ij,a,b,rest,left,right,join,pay,⟨rows,fun x => (shape x).1⟩,eq,
    by rw [eq]; omega⟩

#print axioms at_eight
end PairBarrier.Data
