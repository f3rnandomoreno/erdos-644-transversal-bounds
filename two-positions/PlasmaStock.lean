import PlasmaFrame
import LiveMass

/-!
Live double points in the prescribed four rows. The disjoint-reference
case is handled separately, since some pairs have empty intersection.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Cobertura CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {s T : ℕ} (M : Data α s)
variable {A B C D I J S : Finset α}

def points (A B C : Finset α) := (M.U ∩ A) ∪ (B ∩ C)

/-- The first three rows intersect in pairs. In particular every
point of the fourth row in their union is live. -/
theorem full_cut (a : A∈M.family) (b : M.Base B) (c : M.Base C) (D : Finset α) :
    let K : Frame α := ⟨A,B,C,D⟩
    cut K D = D ∩ FocusBridge.base K ∧ dead K = ∅ := by
  let K : Frame α := ⟨A,B,C,D⟩
  obtain ⟨x,hx⟩ := M.meet b a
  obtain ⟨y,hy⟩ := M.meet c a
  obtain ⟨z,hz⟩ := M.meet b (.inr (.inr c))
  obtain ⟨xb,xa⟩ := mem_inter.mp hx
  obtain ⟨yc,ya⟩ := mem_inter.mp hy
  obtain ⟨zb,zc⟩ := mem_inter.mp hz
  have all : D ∩ FocusBridge.base K ⊆ live K := by
    intro w hw
    obtain ⟨wd,wx⟩ := mem_inter.mp hw
    refine live_mem.mpr ⟨wx,?_⟩
    rcases mem_union.mp wx with u|wc
    · rcases mem_union.mp u with wa|wb
      · exact ⟨z,.inl wa,.inr zb,.inr zc,.inl wd⟩
      exact ⟨y,.inr ya,.inl wb,.inr yc,.inl wd⟩
    exact ⟨x,.inr xa,.inr xb,.inl wc,.inl wd⟩
  change cut K D = D ∩ FocusBridge.base K ∧ dead K = ∅
  refine ⟨Subset.antisymm ?_ (subset_inter all inter_subset_left),?_⟩
  · intro w hw
    obtain ⟨l,wd⟩ := mem_inter.mp hw
    exact mem_inter.mpr ⟨wd,(live_mem.mp l).1⟩
  exact sdiff_eq_empty_iff_subset.mpr (by rw [inter_comm]; exact all)

/-- The points of A in the base are in B or C. If A and D are
opposite, B ∩ C is contained in D and can use a point of A. -/
theorem support_frame (a : A∈M.family) (d : D∈M.family) (ne : A ≠ D)
    (b : M.Base B) (c : M.Base C) (join : B ∪ C = M.U \ J)
    (tri : A ∩ B ∩ C = ∅) (jd : J ⊆ D \ A) :
    LiveMass.Support (⟨A,B,C,D⟩ : Frame α) M.U (M.points A B C) := by
  let K : Frame α := ⟨A,B,C,D⟩
  have covered : M.U ∩ A ⊆ B ∪ C := by
    rw [join]
    intro x h
    obtain ⟨xu,xa⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨xu,fun xj => (mem_sdiff.mp (jd xj)).2 xa⟩
  have either : (A ∩ D).Nonempty ∨ (Disjoint A D ∧ M.U ⊆ A ∪ D) := by
    by_cases ba : M.Base A
    · exact .inl (M.meet ba d)
    by_cases bd : M.Base D
    · rw [inter_comm A D]
      exact .inl (M.meet bd a)
    exact .inr (M.opposite_rows a d ne ba bd)
  obtain ⟨u,hu⟩ := M.meet b d
  obtain ⟨v,hv⟩ := M.meet c d
  obtain ⟨ub,ud⟩ := mem_inter.mp hu
  obtain ⟨vc,vd⟩ := mem_inter.mp hv
  refine ⟨union_subset inter_subset_left (inter_subset_left.trans b.1),?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with first|other
    · have xa := (mem_inter.mp first).2
      refine live_mem.mpr ⟨mem_union_left _ (mem_union_left _ xa),?_⟩
      rcases mem_union.mp (covered first) with xb|xc
      · exact ⟨v,.inl xa,.inl xb,.inr vc,.inr vd⟩
      exact ⟨u,.inl xa,.inr ub,.inl xc,.inr ud⟩
    obtain ⟨xb,xc⟩ := mem_inter.mp other
    refine live_mem.mpr ⟨mem_union_right _ xc,?_⟩
    rcases either with ⟨z,hz⟩ | ⟨_,cover⟩
    · exact ⟨z,.inr (mem_inter.mp hz).1,.inl xb,.inl xc,.inr (mem_inter.mp hz).2⟩
    have nd : x ∉ A := by
      intro xa
      have h : x ∈ A ∩ B ∩ C := mem_inter.mpr ⟨mem_inter.mpr ⟨xa,xb⟩,xc⟩
      rw [tri] at h
      exact notMem_empty _ h
    have xd := (mem_union.mp (cover (b.1 xb))).resolve_left nd
    obtain ⟨z,za⟩ := card_pos.mp (show 0 < A.card by rw [M.uniform a]; have := M.pos; omega)
    exact ⟨z,.inr za,.inl xb,.inl xc,.inl xd⟩
  intro x hx
  rcases mem_union.mp hx with first|other
  · have xa := (mem_inter.mp first).2
    rcases mem_union.mp (covered first) with xb|xc
    · exact .inl ⟨xa,xb⟩
    exact .inr (.inl ⟨xa,xc⟩)
  exact .inr (.inr (mem_inter.mp other))

/-- The common veto J bounds the size of the contact with D. The
number of live double points outside D is larger than 6s, including
the case of opposite references. -/
theorem stock (margin : 3*(10*s)+2 ≤ 4*T)
    (a : A∈M.family) (d : D∈M.family) (b : M.Base B) (c : M.Base C)
    (join : B ∪ C = M.U \ J) (tri : A ∩ B ∩ C = ∅)
    (jx : J ⊆ D \ (A ∪ B ∪ C)) (cj : J.card=T-5*s) :
    (D ∩ (A ∪ B ∪ C)).card + (4*T-3*(10*s))/2 ≤ T ∧
    LiveMass.Support (⟨A,B,C,D⟩ : Frame α) M.U (M.points A B C) ∧
    12*s < (M.points A B C).card ∧ 6*s < (M.points A B C \ D).card := by
  have jd : J ⊆ D \ A := jx.trans (sdiff_subset_sdiff (Subset.refl _)
    (subset_union_left.trans subset_union_left))
  have pos := M.pos
  have ne : A ≠ D := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < J.card by omega)
    obtain ⟨xd,na⟩ := mem_sdiff.mp (jd hx)
    exact fun eq => na (eq.symm ▸ xd)
  have st := M.support_frame a d ne b c join tri jd
  have ka := M.uniform a
  have kd := M.uniform d
  have kb := b.2
  have kc := c.2
  have ma := M.big a
  have md := M.big d
  have zj := card_le_card jx
  have z := card_sdiff_add_card_inter D (A ∪ B ∪ C)
  have p := card_union_add_card_inter B C
  rw [join] at p
  have v := card_sdiff_add_card_inter M.U J
  rw [M.cu] at v
  have cost := card_sdiff_add_card_inter D M.U
  rw [inter_comm D] at cost
  have om := card_le_card (show J \ M.U ⊆ D \ M.U from
    sdiff_subset_sdiff (jd.trans sdiff_subset) (Subset.refl _))
  have om' := card_sdiff_add_card_inter J M.U
  rw [inter_comm J] at om'
  have sep : Disjoint (M.U ∩ A) (B ∩ C) := by
    refine disjoint_left.mpr ?_
    intro x h q
    obtain ⟨xb,xc⟩ := mem_inter.mp q
    have t : x ∈ A ∩ B ∩ C :=
      mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp h).2,xb⟩,xc⟩
    rw [tri] at t
    exact notMem_empty _ t
  have mass : (M.points A B C).card = (M.U ∩ A).card + (B ∩ C).card :=
    card_union_of_disjoint sep
  have sub : M.points A B C ⊆ A ∪ B ∪ C :=
    fun _ h => (live_mem.mp (st.alive h)).1
  have hits := card_le_card (inter_subset_inter (Subset.refl D) sub)
  have out := card_sdiff_add_card_inter (M.points A B C) D
  rw [inter_comm _ D] at out
  refine ⟨by omega,st,by omega,?_⟩
  by_cases ba : M.Base A
  · have full := congrArg card (show M.U ∩ A = A from inter_eq_right.mpr ba.1)
    omega
  by_cases bd : M.Base D
  · have full := congrArg card (show M.U ∩ D = D from inter_eq_right.mpr bd.1)
    omega
  have no := (M.opposite_rows a d ne ba bd).1
  have inc : M.U ∩ A ⊆ M.points A B C \ D := by
    intro x h
    exact mem_sdiff.mpr ⟨mem_union_left _ h,disjoint_left.mp no (mem_inter.mp h).2⟩
  have := card_le_card inc
  omega

#print axioms full_cut
#print axioms support_frame
#print axioms stock
end PairBarrier.Data
