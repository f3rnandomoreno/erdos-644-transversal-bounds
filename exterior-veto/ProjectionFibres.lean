import ProjectionSites

/-!
Each D-subset of the residual set gives an admissible extension.
Different successful extensions give different traces on that set.
-/
open Finset
namespace ExteriorReview.Density
variable {α : Type*} [DecidableEq α] {l r b i M D : ℕ}
variable {S T I Q U L : Finset α} {H : Set (Finset α)}
variable {A G : Finset (Finset α)}

theorem structure_of (o : frame S T I Q U l r) :
    Disjoint T I ∧ T ∪ I ⊆ S ∧ Q ⊆ S ∧ Disjoint (T ∪ I) Q := by
  obtain ⟨us,_,tu,it,qu⟩ := o
  have iu : I ⊆ U := it.trans sdiff_subset
  have ti := union_subset tu iu
  exact ⟨disjoint_left.mpr (fun _ x y => (mem_sdiff.mp (it y)).2 x),
    ti.trans us,qu.trans sdiff_subset,
    disjoint_left.mpr (fun _ x y => (mem_sdiff.mp (qu y)).2 (ti x))⟩

theorem size_of (o : frame S T I Q U l r) (bt : T.card = b)
    (ic : I.card = i) (qc : Q.card = l-i) (hi : i ≤ l)
    (n : M+b+l=S.card) : (S \ ((T ∪ I) ∪ Q)).card = M := by
  obtain ⟨d,h,q,dq⟩ := structure_of o
  rw [card_sdiff_of_subset (union_subset h q),card_union_of_disjoint dq,
      card_union_of_disjoint d,bt,ic,qc]
  omega

theorem extensions (o : frame S T I Q U l r) (bt : T.card = b) (ic : I.card = i)
    (nm : (S \ ((T ∪ I) ∪ Q)).card = M) (nd : D+b+i=l+r)
    (all : ∀ X, X ∈ A ↔ frame S T I Q X l r) :
    M.choose D ≤ A.card := by
  let L := S \ ((T ∪ I) ∪ Q)
  obtain ⟨d,h,q,dq⟩ := structure_of o
  let f := fun J : Finset α => (T ∪ I) ∪ J
  have notin {J : Finset α} (hj : J ∈ L.powersetCard D) : Disjoint (T ∪ I) J :=
    disjoint_left.mpr (fun _ x y => (mem_sdiff.mp ((mem_powersetCard.mp hj).1 y)).2
      (mem_union_left _ x))
  have sub (J : Finset α) (hj : J ∈ L.powersetCard D) : f J ∈ A := by
    obtain ⟨jl,jd⟩ := mem_powersetCard.mp hj
    have sz : (f J).card = l+r := by
      unfold f
      rw [card_union_of_disjoint (notin hj),card_union_of_disjoint d,bt,ic,jd]
      omega
    apply (all _).mpr
    refine ⟨union_subset h (jl.trans sdiff_subset),sz,subset_union_left.trans subset_union_left,?_,?_⟩
    · intro a ha
      exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ ha),
        fun z => disjoint_left.mp d z ha⟩
    intro a ha
    refine mem_sdiff.mpr ⟨q ha,?_⟩
    intro z
    rcases mem_union.mp z with j|j
    · exact disjoint_left.mp dq j ha
    exact (mem_sdiff.mp (jl j)).2 (mem_union_right _ ha)
  have recov {J : Finset α} (hj : J ∈ L.powersetCard D) : f J \ (T ∪ I) = J :=
    union_sdiff_cancel_left (notin hj)
  have inj : Set.InjOn f (↑(L.powersetCard D) : Set (Finset α)) := by
    intro J hj K hk eq
    rw [← recov hj, ← recov hk, eq]
  have z := card_le_card_of_injOn f sub inj
  rw [card_powersetCard,show L.card = M from nm] at z
  exact z

theorem witnesses (all : ∀ U, U ∈ A ↔ frame S T I Q U l r)
    (good : ∀ U ∈ G, U ∈ A ∧ succeeds H U T) (Ldef : L = S \ ((T ∪ I) ∪ Q)) :
    ∃ B : Finset (Finset α), G.card ≤ B.card ∧
      ∀ J ∈ B, J ⊆ L ∧ ∃ X ∈ H, I ⊆ X ∧ Disjoint Q X ∧ L ∩ X = J := by
  let f := fun U => U \ (T ∪ I)
  have recov (U) (hu : U ∈ G) : (T ∪ I) ∪ f U = U := by
    obtain ⟨_,_,tu,it,_⟩ := (all U).mp (good _ hu).1
    exact union_sdiff_of_subset (union_subset tu (it.trans sdiff_subset))
  have inj : Set.InjOn f (↑G : Set (Finset α)) := by
    intro U hu V hv eq
    exact (recov U hu).symm.trans ((congrArg (fun J => T ∪ I ∪ J) eq).trans (recov V hv))
  refine ⟨G.image f, (card_image_of_injOn inj).ge, ?_⟩
  intro J hj
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hj
  obtain ⟨ha,_,X,hx,xu,deleted⟩ := good U hu
  obtain ⟨us,_,_,it,qu⟩ := (all U).mp ha
  have xin (a : α) (au : a ∈ U) (nt : a ∉ T) : a ∈ X := by
    by_contra no
    exact nt (deleted (mem_sdiff.mpr ⟨au,no⟩))
  have eq : L ∩ X = f U := by
    rw [Ldef]
    ext a
    have ab := @us a
    have ac := @qu a
    have xp := @xu a
    have nc := xin a
    simp only [f,mem_inter,mem_union,mem_sdiff] at ac ⊢
    grind
  refine ⟨eq ▸ inter_subset_left,X,hx,?_,?_,eq⟩
  · intro a ha
    exact xin a (mem_sdiff.mp (it ha)).1 (mem_sdiff.mp (it ha)).2
  exact disjoint_left.mpr (fun _ aq ax => (mem_sdiff.mp (qu aq)).2 (xu ax))

#print axioms structure_of
#print axioms size_of
#print axioms extensions
#print axioms witnesses
end ExteriorReview.Density
