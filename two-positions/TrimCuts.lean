import TrimFrame

/-!
Arbitrary covers of the graph of covering pairs of a prescribed frame.
We charge only effective vertices in the base U. Research directed by
Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Cobertura CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {s T : ℕ} (M : Data α s)
variable {A B C D I J Z V : Finset α}

private theorem choose_part {K : Frame α} {P Q : Finset α}
    (et : EmptyTriple K) (block : Blocks K Z) (left : P ⊆ M.U) (right : Q ⊆ M.U)
    (edges : ∀ x ∈ P, ∀ y ∈ Q, K.covers x y) :
    P ⊆ M.U ∩ cut K Z ∨ Q ⊆ M.U ∩ cut K Z := by
  by_cases all : P ⊆ M.U ∩ cut K Z
  · exact .inl all
  obtain ⟨x,xp,nx⟩ := not_subset.mp all
  refine .inr (fun y yq => mem_inter.mpr ⟨right yq,?_⟩)
  exact (trimmed et block x y (edges x xp y yq)).resolve_left
    (fun h => nx (mem_inter.mpr ⟨left xp,h⟩))

private theorem mixed (b : M.Base B) (c : M.Base C) (join : M.U \ J ⊆ B ∪ C)
    (tri : A ∩ B ∩ C = ∅) (ab : 4*s ≤ (A ∩ B).card)
    (smallAB : (A ∩ B).card ≤ 5*s) (bc : (B ∩ C).card = 2*s+(M.U ∩ J).card)
    (large : 3*s < 2*(M.U ∩ J).card)
    (split : M.U ⊆ A ∪ D ∨ 19*s ≤ (M.U ∩ A).card+(M.U ∩ D).card)
    (inc : M.U ∩ A ⊆ (A ∩ B) ∪ (A ∩ C))
    (ba : A ∩ B ⊆ V) (bd : D ∩ B ⊆ V)
    (last : B ∩ C ⊆ V ∨ M.U ∩ D ∩ A ⊆ V) :
    6*s ≤ V.card ∧ (7*s ≤ V.card ∨ 19*s ≤ (M.U ∩ A).card+(M.U ∩ D).card) := by
  have kb := b.2
  have kc := c.2
  have sep : Disjoint (A ∩ B) (B ∩ C) := by
    refine disjoint_left.mpr ?_
    intro x h g
    have q := mem_inter.mpr ⟨h,(mem_inter.mp g).2⟩
    rw [tri] at q
    exact notMem_empty _ q
  rcases last with e | e
  · have less := card_le_card (union_subset ba e)
    rw [card_union_of_disjoint sep] at less
    exact ⟨by omega,.inl (by omega)⟩
  rcases split with cover | wide
  · have sub : B ⊆ V := by
      intro x xb
      rcases mem_union.mp (cover (b.1 xb)) with xa|xd
      · exact ba (mem_inter.mpr ⟨xa,xb⟩)
      exact bd (mem_inter.mpr ⟨xd,xb⟩)
    have := card_le_card sub
    exact ⟨by omega,.inl (by omega)⟩
  have part : Disjoint (A ∩ C) (B ∩ C) := by
    refine disjoint_left.mpr ?_
    intro x h g
    have q : x ∈ A ∩ B ∩ C :=
      mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_inter.mp g).1⟩,(mem_inter.mp h).2⟩
    rw [tri] at q
    exact notMem_empty _ q
  let L := (A ∩ C) ∪ (B ∩ C)
  have size : L.card = (A ∩ C).card+(B ∩ C).card := card_union_of_disjoint part
  have quota := card_sdiff_add_card_eq_card (show L ⊆ C from
    union_subset inter_subset_right inter_subset_right)
  have cover : M.U ∩ D ⊆ V ∪ (M.U ∩ J) ∪ (C \ L) := by
    intro x h
    obtain ⟨xu,xd⟩ := mem_inter.mp h
    by_cases v : x ∈ V
    · exact mem_union_left _ (mem_union_left _ v)
    by_cases xj : x ∈ J
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨xu,xj⟩))
    have nb : x ∉ B := fun xb => v (bd (mem_inter.mpr ⟨xd,xb⟩))
    have na : x ∉ A := fun xa => v (e (mem_inter.mpr ⟨h,xa⟩))
    have xc := (mem_union.mp (join (mem_sdiff.mpr ⟨xu,xj⟩))).resolve_left nb
    exact mem_union_right _ (mem_sdiff.mpr ⟨xc,by simp [L,na,nb]⟩)
  have := card_le_card cover
  have := card_union_le (V ∪ (M.U ∩ J)) (C \ L)
  have := card_union_le V (M.U ∩ J)
  have := card_le_card inc
  have := card_union_le (A ∩ B) (A ∩ C)
  exact ⟨by omega,.inr wide⟩


/-- Every effective blocking set consumes enough points of U to force
an intersection of three replies on a live double point. -/
theorem cut_price (margin : 3*(10*s)+2 ≤ 4*T) (small : 3*T < 23*s)
    (a : A∈M.family) (d : D∈M.family) (b : M.Base B) (c : M.Base C)
    (join : B ∪ C = M.U \ J) (tri : A ∩ B ∩ C = ∅)
    (ia : I ⊆ A) (ci : I.card=5*s) (bi : Disjoint B I) (cr : Disjoint C (A \ I))
    (jd : J ⊆ D \ A) (cj : J.card=T-5*s)
    (block : Blocks (⟨A,B,C,D⟩ : Frame α) Z) :
    let V := M.U ∩ cut (⟨A,B,C,D⟩ : Frame α) Z
    6*s ≤ V.card ∧ 25*s < (M.points A B C).card + 2*V.card := by
  let K : Frame α := ⟨A,B,C,D⟩
  let V := M.U ∩ cut K Z
  have et : EmptyTriple K := tri
  have pos := M.pos
  have ne : A ≠ D := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < J.card by omega)
    obtain ⟨xd,na⟩ := mem_sdiff.mp (jd hx)
    exact fun eq => na (eq.symm ▸ xd)
  have ka := M.uniform a
  have kd := M.uniform d
  have kb := b.2
  have kc := c.2
  have ma := M.big a
  have md := M.big d
  have split : M.U ⊆ A ∪ D ∨ 19*s ≤ (M.U ∩ A).card+(M.U ∩ D).card := by
    by_cases ba : M.Base A
    · rw [inter_eq_right.mpr ba.1]
      exact .inr (by omega)
    by_cases bd : M.Base D
    · rw [inter_eq_right.mpr bd.1]
      exact .inr (by omega)
    exact .inl (M.opposite_rows a d ne ba bd).2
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
  have top := card_le_card (show M.U ∩ J ⊆ J from inter_subset_right)
  have bc : (B ∩ C).card=2*s+(M.U ∩ J).card := by omega
  have large : 3*s < 2*(M.U ∩ J).card := by omega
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
  have inc : M.U ∩ A ⊆ (A ∩ B) ∪ (A ∩ C) := by
    intro x h
    obtain ⟨xu,xa⟩ := mem_inter.mp h
    have nj : x ∉ J := fun xj => (mem_sdiff.mp (jd xj)).2 xa
    have sub : M.U \ J ⊆ B ∪ C := join.ge
    rcases mem_union.mp (sub (mem_sdiff.mpr ⟨xu,nj⟩)) with xb|xc
    · exact mem_union_left _ (mem_inter.mpr ⟨xa,xb⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨xa,xc⟩)
  have ma' := card_le_card inc
  have cutA := card_union_le (A ∩ B) (A ∩ C)
  have ab := card_le_card (show A ∩ B ⊆ A \ I from fun _ h =>
    mem_sdiff.mpr ⟨(mem_inter.mp h).1,disjoint_left.mp bi (mem_inter.mp h).2⟩)
  have ac := card_le_card (show A ∩ C ⊆ I from by
    intro x h
    obtain ⟨xa,xc⟩ := mem_inter.mp h
    exact Classical.byContradiction fun ni => disjoint_left.mp cr xc (mem_sdiff.mpr ⟨xa,ni⟩))
  have costA := card_sdiff_add_card_eq_card ia
  have first : D ∩ B ⊆ V ∨ A ∩ C ⊆ V := by
    apply M.choose_part et block (inter_subset_right.trans b.1) (inter_subset_right.trans c.1)
    intro x h y g
    obtain ⟨xd,xb⟩ := mem_inter.mp h
    obtain ⟨ya,yc⟩ := mem_inter.mp g
    exact ⟨.inr ya,.inl xb,.inr yc,.inl xd⟩
  have second : D ∩ C ⊆ V ∨ A ∩ B ⊆ V := by
    apply M.choose_part et block (inter_subset_right.trans c.1) (inter_subset_right.trans b.1)
    intro x h y g
    obtain ⟨xd,xc⟩ := mem_inter.mp h
    obtain ⟨ya,yb⟩ := mem_inter.mp g
    exact ⟨.inr ya,.inr yb,.inl xc,.inl xd⟩
  have last : B ∩ C ⊆ V ∨ M.U ∩ D ∩ A ⊆ V := by
    apply M.choose_part et block (inter_subset_right.trans c.1)
      (inter_subset_left.trans inter_subset_left)
    intro x h y g
    obtain ⟨xb,xc⟩ := mem_inter.mp h
    obtain ⟨yd,ya⟩ := mem_inter.mp g
    exact ⟨.inr ya,.inl xb,.inl xc,.inr (mem_inter.mp yd).2⟩
  change 6*s ≤ V.card ∧ 25*s < (M.points A B C).card + 2*V.card
  rcases first with db|ca <;> rcases second with dc|ba
  · have sub : M.U ∩ D ⊆ V ∪ (M.U ∩ J) := by
      intro x h
      obtain ⟨xu,xd⟩ := mem_inter.mp h
      by_cases xj : x ∈ J
      · exact mem_union_right _ (mem_inter.mpr ⟨xu,xj⟩)
      have rest : M.U \ J ⊆ B ∪ C := join.ge
      rcases mem_union.mp (rest (mem_sdiff.mpr ⟨xu,xj⟩)) with xb|xc
      · exact mem_union_left _ (db (mem_inter.mpr ⟨xd,xb⟩))
      exact mem_union_left _ (dc (mem_inter.mpr ⟨xd,xc⟩))
    have := card_le_card sub
    have := card_union_le V (M.U ∩ J)
    exact ⟨by omega,by omega⟩
  · obtain ⟨low,more⟩ := M.mixed b c join.ge tri (by omega) (by omega) bc large
      split inc ba db last
    exact ⟨low,by omega⟩
  · have tri' : A ∩ C ∩ B = ∅ := by rwa [inter_right_comm]
    have join' : M.U \ J ⊆ C ∪ B := by rw [union_comm]; exact join.ge
    rw [inter_comm B C] at bc last
    rw [union_comm] at inc
    obtain ⟨low,more⟩ := M.mixed c b join' tri' (by omega) (by omega) bc large
      split inc ca dc last
    exact ⟨low,by omega⟩
  have := card_le_card (inc.trans (union_subset ba ca))
  exact ⟨by omega,by omega⟩

#print axioms cut_price
end PairBarrier.Data
