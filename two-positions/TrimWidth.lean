import TrimModel

/-!
Sharp threshold in the restricted model for the strict union step
of the prescribed four-row theorem. Even a prescribed maximally distant
base pair can witness failure at the upper endpoint.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset
variable {α : Type*} [DecidableEq α] {m T T₀ : ℕ} (M : Data α m)
variable {A D I J Z : Finset α}

/-- Required width for every prescribed row, fourth row and two veto blocks. -/
def TrimWide (Z : Finset α) (T : ℕ) : Prop :=
  ∀ A ∈ M.trim Z, ∀ D ∈ M.trim Z, ∀ I ⊆ A, I.card=5*m →
    ∀ J ⊆ D \ A, J.card=T-5*m →
    ∃ B ∈ M.trim Z, ∃ C ∈ M.trim Z,
      Disjoint B I ∧ Disjoint C (A \ I) ∧ J ⊆ D \ (A ∪ B ∪ C) ∧
        2*T < (A ∪ B ∪ C).card

theorem trim_wide_lower (core : Z ⊆ M.U) (sizeZ : Z.card=T₀+1) (high : T₀≤8*m)
    (under : T≤T₀) (budget : 5*m≤T) (room : 3*T < 23*m) : M.TrimWide Z T := by
  intro A a D _ I ia ci J j cj
  let V := M.U \ (A ∪ J)
  have size := M.uniform a.1
  have vlim : V.card < 10*m := by
    have := M.pos
    have := M.big a.1
    have := card_sdiff_add_card_inter M.U A
    rw [M.cu] at this
    have h : V ⊆ M.U \ A := by
      intro x p
      obtain ⟨xu,n⟩ := mem_sdiff.mp p
      exact mem_sdiff.mpr ⟨xu,fun q => n (mem_union_left _ q)⟩
    have := card_le_card h
    omega
  have su : V ⊆ M.U \ (I ∪ J) := by
    intro x p
    obtain ⟨xu,n⟩ := mem_sdiff.mp p
    exact mem_sdiff.mpr ⟨xu,fun q => n (union_subset_union ia (Subset.refl _) q)⟩
  have := M.pos
  have := card_union_le I J
  obtain ⟨B,_,b,vb,bs⟩ := M.trim_choose core sizeZ high (V:=I ∪ J) (by omega) su vlim
  have := card_sdiff_of_subset ia
  have := card_union_le (A \ I) J
  obtain ⟨C,c,cc⟩ := M.trim_resistant core sizeZ high ((A \ I) ∪ J) (by omega)
  obtain ⟨bi,bj⟩ := disjoint_union_right.mp bs
  obtain ⟨ca,cj'⟩ := disjoint_union_right.mp cc
  refine ⟨B,b,C,c,bi,ca,?_,?_⟩
  · intro x xj
    obtain ⟨xd,na⟩ := mem_sdiff.mp (j xj)
    refine mem_sdiff.mpr ⟨xd,?_⟩
    intro h
    rcases mem_union.mp h with ab|xc
    · exact (mem_union.mp ab).elim na (disjoint_right.mp bj xj)
    · exact disjoint_right.mp cj' xj xc
  have core : M.U \ J ⊆ A ∪ B ∪ C := by
    intro x h
    obtain ⟨xu,nj⟩ := mem_sdiff.mp h
    apply mem_union_left
    by_cases xa : x∈A
    · exact mem_union_left _ xa
    exact mem_union_right _ (vb (mem_sdiff.mpr ⟨xu,fun p => (mem_union.mp p).elim xa nj⟩))
  have := card_le_card core
  have jlim := card_sdiff_add_card_inter M.U J
  rw [M.cu] at jlim
  have := card_le_card (show M.U ∩ J ⊆ J from inter_subset_right)
  omega

/-- At and above the threshold, one can prescribe a maximally
distant pair of base rows and a common veto meeting both references.
All replies avoiding that veto are base rows. -/
theorem trim_wide_ceiling (core : Z ⊆ M.U) (sizeZ : Z.card=T₀+1) (high : T₀≤8*m)
    (under : T≤T₀) (large : 23*m≤3*T) :
    ∃ A ∈ M.trim Z, ∃ D ∈ M.trim Z, (A ∩ D).card=2*m ∧
      ∃ J ⊆ D \ A, J.card=T-5*m ∧
        ∀ B ∈ M.trim Z, ∀ C ∈ M.trim Z, Disjoint B J → Disjoint C J →
          (A ∪ B ∪ C).card ≤ 2*T := by
  have := M.pos
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<M.X.card by rw [M.cx]; omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<M.Y.card by rw [M.cy]; omega)
  have sub : ({x,y} : Finset α) ⊆ M.U := by
    intro z h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact mem_union_left _ hx
    · exact mem_union_right _ hy
  obtain ⟨J,hit,ju,cj⟩ := exists_subsuperset_card_eq (n:=T-5*m) sub
    (by have := card_le_two (a:=x) (b:=y); omega) (by rw [M.cu]; omega)
  obtain ⟨A,a,af,_,aj⟩ := M.trim_choose core sizeZ high (V:=J) (by omega)
    (P:=∅) (empty_subset _) (by simp; omega)
  have ua : (M.U \ A).card=8*m := M.omitted a
  obtain ⟨D,baseD,df,sup,_⟩ := M.trim_choose core sizeZ high (V:=∅) (by simp)
    (P:=M.U \ A) (by rw [sdiff_empty]; exact sdiff_subset) (by omega)
  obtain ⟨du,cd⟩ := baseD
  have full : A ∪ D = M.U := by
    apply Subset.antisymm (union_subset a.1 du)
    intro z h
    by_cases za : z ∈ A
    · exact mem_union_left _ za
    · exact mem_union_right _ (sup (mem_sdiff.mpr ⟨h,za⟩))
  have both : (A ∩ D).card=2*m := by
    have := card_union_add_card_inter A D
    rw [full,M.cu,a.2,cd] at this
    omega
  have jd : J ⊆ D \ A := by
    intro z h
    have n := disjoint_right.mp aj h
    exact mem_sdiff.mpr ⟨sup (mem_sdiff.mpr ⟨ju h,n⟩),n⟩
  have all (B : Finset α) (b : B∈M.trim Z) (dis : Disjoint B J) : B ⊆ M.U \ J := by
    have core : B ⊆ M.U := by
      rcases b.1 with rfl|rfl|p
      · exact (disjoint_left.mp dis (mem_union_left _ hx) (hit (by simp))).elim
      · exact (disjoint_left.mp dis (mem_union_left _ hy) (hit (by simp))).elim
      exact p.1
    exact fun _ z => mem_sdiff.mpr ⟨core z,disjoint_left.mp dis z⟩
  refine ⟨A,af,D,df,both,J,jd,cj,?_⟩
  intro B b C c bj cj'
  have u := card_le_card (union_subset (union_subset (all A af aj) (all B b bj)) (all C c cj'))
  rw [card_sdiff_of_subset ju,M.cu] at u
  omega

theorem trim_width_iff (core : Z ⊆ M.U) (sizeZ : Z.card=T₀+1) (high : T₀≤8*m)
    (under : T≤T₀) (budget : 5*m≤T) : M.TrimWide Z T ↔ 3*T<23*m := by
  refine ⟨?_,M.trim_wide_lower core sizeZ high under budget⟩
  intro ok
  by_contra! h
  obtain ⟨A,a,D,d,_,J,j,cj,cap⟩ := M.trim_wide_ceiling core sizeZ high under h
  obtain ⟨I,ia,ci⟩ := exists_subset_card_eq (s:=A) (n:=5*m) (by rw [M.uniform a.1]; omega)
  obtain ⟨B,b,C,c,_,_,sub,wide⟩ := ok A a D d I ia ci J j cj
  have bj : Disjoint B J := disjoint_left.mpr (fun _ z w =>
    (mem_sdiff.mp (sub w)).2 (mem_union_left _ (mem_union_right _ z)))
  have cj' : Disjoint C J := disjoint_left.mpr (fun _ z w =>
    (mem_sdiff.mp (sub w)).2 (mem_union_right _ z))
  exact (not_lt_of_ge (cap B b C c bj cj')) wide

#print axioms trim_wide_lower
#print axioms trim_wide_ceiling
#print axioms trim_width_iff
end PairBarrier.Data

