import TrimModel
import PlasmaStock

/-!
Preserving the prescribed frame after trimming the fixed-pair family.
The two base replies still cover every unvetoed point of the base.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Cobertura CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {s T T₀ : ℕ} (M : Data α s)
variable {A B C D I J W : Finset α}

theorem trim_fill (good : M.Good W T₀) (small : 3*T₀ < 23*s)
    (margin : 3*(10*s)+2 ≤ 4*T) (bound : T ≤ T₀)
    (a : A∈M.trim W) (ia : I ⊆ A) (ci : I.card=5*s)
    (jd : J ⊆ D \ A) (cj : J.card=T-5*s) :
    ∃ B C, M.Base B ∧ M.Base C ∧ B∈M.trim W ∧ C∈M.trim W ∧
      Disjoint B I ∧ Disjoint C (A \ I) ∧ B ∪ C = M.U \ J ∧
      A ∩ B ∩ C = ∅ ∧ J ⊆ D \ (A ∪ B ∪ C) ∧ 2*T < (A ∪ B ∪ C).card := by
  let V := M.U \ J
  have ka := M.uniform a.1
  have sa := card_sdiff_add_card_eq_card ia
  have aj : Disjoint A J := (sdiff_disjoint.mono_left jd).symm
  have sub : M.U ∩ (A \ I) ⊆ M.U \ (I ∪ J) := by
    intro x h
    obtain ⟨xu,h'⟩ := mem_inter.mp h
    obtain ⟨xa,ni⟩ := mem_sdiff.mp h'
    exact mem_sdiff.mpr ⟨xu,fun q => (mem_union.mp q).elim ni (disjoint_left.mp aj xa)⟩
  have lo := card_le_card (show M.U ∩ (A \ I) ⊆ A \ I from inter_subset_right)
  have := card_union_le I J
  obtain ⟨B,b,bw,ab,dis⟩ := M.trim_choose good.core good.size (by omega)
    (by omega) sub (by omega)
  obtain ⟨bi,bj⟩ := disjoint_union_right.mp dis
  have bv : B ⊆ V := fun _ h => mem_sdiff.mpr ⟨b.1 h,disjoint_left.mp bj h⟩
  have rest : V \ B ⊆ M.U \ ((A \ I) ∪ J) := by
    intro x h
    obtain ⟨xv,nb⟩ := mem_sdiff.mp h
    obtain ⟨xu,nj⟩ := mem_sdiff.mp xv
    exact mem_sdiff.mpr ⟨xu,fun q => (mem_union.mp q).elim
      (fun xai => nb (ab (mem_inter.mpr ⟨xu,xai⟩))) nj⟩
  have count := card_sdiff_add_card_eq_card bv
  have kb := b.2
  have top := card_le_card (show V ⊆ M.U from sdiff_subset)
  rw [M.cu] at top
  have := card_union_le (A \ I) J
  obtain ⟨C,c,cw,cc,dis'⟩ := M.trim_choose good.core good.size (by omega)
    (by omega) rest (by omega)
  obtain ⟨cr,cj'⟩ := disjoint_union_right.mp dis'
  have cv : C ⊆ V := fun _ h => mem_sdiff.mpr ⟨c.1 h,disjoint_left.mp cj' h⟩
  have join : B ∪ C = V := by
    refine Subset.antisymm (union_subset bv cv) ?_
    intro x hx
    by_cases h : x ∈ B
    · exact mem_union_left _ h
    exact mem_union_right _ (cc (mem_sdiff.mpr ⟨hx,h⟩))
  have tri : A ∩ B ∩ C = ∅ := by
    refine disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr ?_)
    intro x h q
    obtain ⟨xa,xb⟩ := mem_inter.mp h
    exact disjoint_left.mp cr q (mem_sdiff.mpr ⟨xa,disjoint_left.mp bi xb⟩)
  refine ⟨B,C,b,c,bw,cw,bi,cr,join,tri,?_,?_⟩
  · intro x xj
    obtain ⟨xd,na⟩ := mem_sdiff.mp (jd xj)
    rw [union_assoc,join]
    exact mem_sdiff.mpr ⟨xd,by simp [V,na,xj]⟩
  rw [union_assoc,join]
  have low := card_sdiff_add_card_inter M.U J
  rw [M.cu] at low
  have := card_le_card (show M.U ∩ J ⊆ J from inter_subset_right)
  have := card_le_card (show M.U \ J ⊆ A ∪ V from subset_union_right)
  omega

#print axioms trim_fill
end PairBarrier.Data
