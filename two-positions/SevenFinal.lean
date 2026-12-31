import SevenEdges

/-!
The obstruction with five supplements forces the distinguished
base row to contain at least three tenths of its rank on each side.
The inner pairs of the reference side eliminate the final star.
Research directed by Fernando Moreno Ruiz.
-/
namespace FiveMasks
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ}

namespace Scheme
variable (s : Scheme α ι m)

private theorem leaves {i j : ι} (large : 7*m<s.V.card)
    (all : ∀ x∈s.Z, i∈s.p x) (ij : i≠j)
    {x : α} (xz : x∈s.Z) (ex : s.p x={i,j}) :
    ∃ k, i≠k ∧ j≠k ∧ ∃ t∈s.Z, s.p t={i,k} := by
  by_contra no
  have sub : s.Z ⊆ s.A i ∩ s.A j := by
    intro t tz
    obtain ⟨k,ik,eq⟩ := pair_at (s.z_data tz).2 (all t tz)
    have jk : j=k := by
      by_contra ne
      exact no ⟨k,ik,ne,t,tz,eq⟩
    have tx := (s.z_data tz).1
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨tx,all t tz⟩,mem_filter.mpr ⟨tx,by simp [eq,jk]⟩⟩
  have both : s.Z ∪ s.U ⊆ s.A i ∪ s.A j :=
    union_subset ((sub.trans inter_subset_left).trans subset_union_left) (s.z_lifts xz ex)
  have pay := s.z_cost xz ij ex
  have lo := card_le_card both
  rw [card_union_of_disjoint s.zu] at lo
  have mid := card_le_card sub
  have bill := card_union_add_card_inter (s.A i) (s.A j)
  have := (s.stats7 large).1
  have := s.ten
  unfold a at pay
  omega

private theorem omit_center (large : 7*m<s.V.card) (i : ι) :
    ∃ y∈s.W, i∉s.q y := by
  obtain ⟨y,yw,v,vw,dis⟩ := s.disjoint_y7 large
  by_cases h : i∈s.q y
  · exact ⟨v,vw,disjoint_left.mp dis h⟩
  exact ⟨y,yw,h⟩

private theorem not_star (large : 7*m<s.V.card) {i : ι} (all : ∀ x∈s.Z, i∈s.p x) : False := by
  obtain ⟨x,xz⟩ := (s.nz7 large).1
  obtain ⟨j,ij,ex⟩ := pair_at (s.z_data xz).2 (all x xz)
  obtain ⟨k,ik,jk,t,tz,et⟩ := s.leaves large all ij xz ex
  obtain ⟨y,yw,ni⟩ := s.omit_center large i
  have jy := (hits_pair ex (by rw [inter_comm]; exact s.zw xz yw)).resolve_left ni
  have ky := (hits_pair et (by rw [inter_comm]; exact s.zw tz yw)).resolve_left ni
  have eq := contains_pair (s.w_data yw).2 jk jy ky
  have cover := card_le_card (s.w_lifts yw eq)
  have common : s.Z ⊆ s.A i := fun _ h => mem_filter.mpr ⟨(s.z_data h).1,all _ h⟩
  have sub : s.Z ∪ s.U ⊆ s.A i ∪ (s.A j ∩ s.A k) := by
    apply union_subset (common.trans subset_union_left)
    intro u hu
    by_cases h : u∈s.A i
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_inter.mpr
      ⟨(mem_union.mp (s.z_lifts xz ex hu)).resolve_left h,
       (mem_union.mp (s.z_lifts tz et hu)).resolve_left h⟩)
  have lo := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint s.zu] at lo
  have cij := s.z_cost xz ij ex
  have cik := s.z_cost tz ik et
  unfold a at cij cik
  have := card_le_card common
  have := card_union_add_card_inter (s.A j) (s.A k)
  have := s.ten
  have := s.nx
  have := (s.stats7 large).1
  omega

private theorem not_triangle (large : 7*m<s.V.card)
    {i j k : ι} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (e : ∃ x∈s.Z, s.p x={i,j}) (f : ∃ x∈s.Z, s.p x={i,k})
    (g : ∃ x∈s.Z, s.p x={j,k}) : False := by
  obtain ⟨x,xz,ex⟩ := e
  obtain ⟨u,uz,eu⟩ := f
  obtain ⟨t,tz,et⟩ := g
  let D : Finset ι := {i,j,k}
  have meet (y : α) (h : y∈s.W) : 2 ≤ (D ∩ s.q y).card := by
    exact triangle_two ij ik jk
      (hits_pair ex (by rw [inter_comm]; exact s.zw xz h))
      (hits_pair eu (by rw [inter_comm]; exact s.zw uz h))
      (hits_pair et (by rw [inter_comm]; exact s.zw tz h))
  obtain ⟨y,yw,v,vw,dis⟩ := s.disjoint_y7 large
  have sep : Disjoint (D ∩ s.q y) (D ∩ s.q v) :=
    (dis.mono_left inter_subset_right).mono_right inter_subset_right
  have sum := card_le_card (show D ∩ s.q y ∪ (D ∩ s.q v) ⊆ D from
    union_subset inter_subset_left inter_subset_left)
  rw [card_union_of_disjoint sep] at sum
  have size : D.card=3 := by simp [D,ij,ik,jk]
  have := meet y yw
  have := meet v vw
  omega

theorem v_bound7 : s.V.card ≤ 7*m := by
  by_contra! h
  rcases MaskGraph.star_or_triangle s.Z s.p (s.nz7 h).1
      (fun _ z => (s.z_data z).2) (s.meet_x7 h) with
      ⟨_,all⟩|⟨_,_,_,ij,ik,jk,e,f,g,_⟩
  · exact s.not_star h all
  exact s.not_triangle h ij ik jk e f g

#print axioms v_bound7
end Scheme

theorem bound7 (s : Scheme α ι m) : s.U.card ≤ 7*m ∧ s.V.card ≤ 7*m :=
  ⟨s.u_bound7,s.v_bound7⟩

#print axioms bound7
end FiveMasks
