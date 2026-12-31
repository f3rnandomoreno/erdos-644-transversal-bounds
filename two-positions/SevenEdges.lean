import SevenCounts

/-!
Large V forces two disjoint masks on its side. A triangle consumes
too many incidences. In a star the two large doubleton classes would
share the same central index.
-/
namespace FiveMasks.Scheme
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ}
variable (s : Scheme α ι m)

private theorem triangle_forbidden (large : 7*m<s.V.card)
    {i j k : ι} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (e : ∃ y∈s.W, s.q y={i,j}) (f : ∃ y∈s.W, s.q y={i,k})
    (g : ∃ y∈s.W, s.q y={j,k}) (inside : ∀ y∈s.W, s.q y⊆{i,j,k}) : False := by
  let D : Finset ι := {i,j,k}
  obtain ⟨u,uw,eu⟩ := e
  obtain ⟨v,vw,ev⟩ := f
  obtain ⟨w,ww,ew⟩ := g
  have sub : D ⊆ s.I := by
    have ui := s.qi u (s.vy (s.w_data uw).1)
    have vi := s.qi v (s.vy (s.w_data vw).1)
    rw [eu] at ui
    rw [ev] at vi
    unfold D
    exact insert_subset (ui (by simp))
      (insert_subset (ui (by simp)) (singleton_subset_iff.mpr (vi (by simp))))
  have lo : 2*s.X.card ≤ mass s.X s.p D := by
    apply mass_lower (Subset.refl s.X)
    intro x h
    have cross (z : α) (zw : z∈s.W) := s.xy x h z (s.vy (s.w_data zw).1)
      (Or.inr (s.w_data zw).1)
    exact triangle_two ij ik jk (hits_pair eu (cross u uw)) (hits_pair ev (cross v vw))
      (hits_pair ew (cross w ww))
  have hi : 2*s.W.card ≤ mass s.Y s.q D := by
    apply mass_lower (show s.W ⊆ s.Y from fun _ z => s.vy (s.w_data z).1)
    intro z h
    rw [inter_eq_right.mpr (show s.q z ⊆ D from inside z h),(s.w_data h).2]
  have sum := s.total sub
  have size : D.card=3 := by simp [D,ij,ik,jk]
  rw [size] at sum
  have := s.nx
  have := (s.stats7 large).2.1
  omega

private theorem star_forbidden (large : 7*m<s.V.card)
    {i : ι} (all : ∀ y∈s.W, i∈s.q y) : False := by
  have center : s.W ⊆ s.B i := fun _ h => mem_filter.mpr
    ⟨s.vy (s.w_data h).1,all _ h⟩
  have size : s.W.card ≤ s.b i := card_le_card center
  obtain ⟨_,big,both⟩ := s.stats7 large
  obtain ⟨y,h⟩ := (s.nz7 large).2
  obtain ⟨j,ij,ej⟩ := pair_at (s.w_data h).2 (all _ h)
  have pay := s.w_cost h ij ej
  have ii := s.q_mem h (all _ h)
  have cap := s.cost_at ii
  obtain ⟨v,vw,nj⟩ := exists_mem_notMem_of_card_lt_card
    (show (s.B j).card < s.W.card from show s.b j<s.W.card by omega)
  obtain ⟨k,ik,ek⟩ := pair_at (s.w_data vw).2 (all _ vw)
  have jk : j≠k := by
    intro eq
    exact nj (mem_filter.mpr ⟨s.vy (s.w_data vw).1,by simp [ek,eq]⟩)
  have cost := s.w_cost vw ik ek
  obtain ⟨x,xz,ni⟩ := exists_mem_notMem_of_card_lt_card
    (show (s.A i).card < s.Z.card from show s.a i<s.Z.card by omega)
  have xp : i∉s.p x := fun p => ni (mem_filter.mpr ⟨(s.z_data xz).1,p⟩)
  have jx := (hits_pair ej (s.zw xz h)).resolve_left xp
  have kx := (hits_pair ek (s.zw xz vw)).resolve_left xp
  have px := contains_pair (s.z_data xz).2 jk jx kx
  have sum := s.z_mask xz
  have eq : mass s.Y s.q (s.p x) = s.b j+s.b k := by
    rw [px,mass,sum_pair jk]
    rfl
  omega

theorem disjoint_y7 (large : 7*m<s.V.card) :
    ∃ y∈s.W, ∃ v∈s.W, Disjoint (s.q y) (s.q v) := by
  by_contra! h
  have meet (x : α) (hx : x∈s.W) (y : α) (hy : y∈s.W) :
      (s.q x ∩ s.q y).Nonempty := by
    by_contra no
    apply h x hx y hy
    exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp no)
  rcases MaskGraph.star_or_triangle s.W s.q (s.nz7 large).2
      (fun _ z => (s.w_data z).2) meet with ⟨i,all⟩|⟨_,_,_,ij,ik,jk,e,f,g,sub⟩
  · exact s.star_forbidden large all
  exact s.triangle_forbidden large ij ik jk e f g sub

private theorem crosses {P Q R : Finset ι} (two : P.card=2)
    (dis : Disjoint Q R) (a : (P ∩ Q).Nonempty) (b : (P ∩ R).Nonempty) :
    P ⊆ Q ∪ R := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,l⟩ := b
  obtain ⟨ip,iq⟩ := mem_inter.mp h
  obtain ⟨jp,jr⟩ := mem_inter.mp l
  have ne : i≠j := fun e => disjoint_left.mp dis iq (e.symm ▸ jr)
  rw [contains_pair two ne ip jp]
  exact insert_subset (mem_union_left _ iq) (singleton_subset_iff.mpr (mem_union_right _ jr))

theorem meet_x7 (large : 7*m<s.V.card) (x : α) (xz : x∈s.Z)
    (t : α) (tz : t∈s.Z) : (s.p x ∩ s.p t).Nonempty := by
  obtain ⟨y,yw,v,vw,dis⟩ := s.disjoint_y7 large
  have d : s.p x ∪ s.p t ⊆ s.q y ∪ s.q v := union_subset
    (crosses (s.z_data xz).2 dis (s.zw xz yw) (s.zw xz vw))
    (crosses (s.z_data tz).2 dis (s.zw tz yw) (s.zw tz vw))
  have low := s.w_mask yw
  have low' := s.w_mask vw
  have sum := s.total (union_subset (s.qi _ (s.vy (s.w_data yw).1)) (s.qi _ (s.vy (s.w_data vw).1)))
  have size : (s.q y ∪ s.q v).card=4 := by
    rw [card_union_of_disjoint dis,(s.w_data yw).2,(s.w_data vw).2]
  rw [size,mass,sum_union dis] at sum
  have v₁ := s.z_mask xz
  have v₂ := s.z_mask tz
  have le : mass s.Y s.q (s.p x ∪ s.p t) ≤ mass s.Y s.q (s.q y ∪ s.q v) :=
    sum_le_sum_of_subset d
  by_contra no
  have dc : Disjoint (s.p x) (s.p t) :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp no)
  rw [mass,sum_union dc] at le
  unfold mass at low low' v₁ v₂
  have := s.nx
  omega

#print axioms disjoint_y7
#print axioms meet_x7
end FiveMasks.Scheme
