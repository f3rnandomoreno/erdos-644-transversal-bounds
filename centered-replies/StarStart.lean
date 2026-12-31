import ThreeStars

/-!
Select the first reply. Its exterior mass creates at least as many
additional omissions on the two prescribed rows. These omissions can
be allocated after the first response.
Research directed by Fernando Moreno Ruiz.
-/
namespace ThreeStars
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B I Y U V X Z F A0 A1 A2 A3 T1 T2 T3 : Finset α}
variable {k T t w u a b p vq vs c2 c3 : ℕ}

theorem first (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ka : A.card=k) (ay : A ⊆ Y) (cy : Y.card=k+T+t)
    (ia : I ⊆ A) (iu : I.card ≤ u) (ut : u ≤ T) (tk : T ≤ k) :
    ∃ F ∈ H, ∃ U V : Finset α, I ⊆ U ∧ U ⊆ A ∧ V ⊆ Y \ A ∧ Disjoint F (U ∪ V) ∧
      ∃ a b : ℕ, a+b=(F \ Y).card ∧ U.card=u+a ∧ V.card=T-u+b := by
  obtain ⟨L,il,la,cl⟩ := exists_subsuperset_card_eq (n:=u) ia iu (by omega)
  have ys := card_sdiff_add_card_eq_card ay
  obtain ⟨M,my,cm⟩ := exists_subset_card_eq (s:=Y \ A) (n:=T-u) (by omega)
  obtain ⟨F,f,di⟩ := hr (L ∪ M) (by have := card_union_le L M; omega)
  obtain ⟨fl,fm⟩ := disjoint_union_right.mp di
  have lf : L ⊆ A \ F := fun _ h => mem_sdiff.mpr ⟨la h,disjoint_left.mp fl.symm h⟩
  have mf : M ⊆ (Y \ A) \ F := fun _ h => mem_sdiff.mpr ⟨my h,disjoint_left.mp fm.symm h⟩
  have holes : (A \ F).card + ((Y \ A) \ F).card = (Y \ F).card := by
    have d : Disjoint (A \ F) ((Y \ A) \ F) :=
      (show Disjoint A (Y \ A) from sdiff_disjoint.symm).mono sdiff_subset sdiff_subset
    have eq : (A \ F) ∪ ((Y \ A) \ F) = Y \ F := by
      ext x
      have := @ay x
      simp only [mem_union,mem_sdiff]
      grind
    rw [← card_union_of_disjoint d,eq]
  have hit := card_sdiff_add_card_inter F Y
  have rev := card_sdiff_add_card_inter Y F
  rw [inter_comm Y F] at rev
  have kf := un _ f
  have lo := card_le_card lf
  have hi := card_le_card mf
  let a := min (F \ Y).card ((A \ F).card-u)
  let b := (F \ Y).card-a
  have part : a+b=(F \ Y).card ∧ u+a≤(A \ F).card ∧ T-u+b≤((Y \ A) \ F).card := by
    unfold b a
    omega
  obtain ⟨U,lu,uf,cu⟩ := exists_subsuperset_card_eq (n:=u+a) lf (by omega) part.2.1
  obtain ⟨V,_,vf,cv⟩ := exists_subsuperset_card_eq (n:=T-u+b) mf (by omega) part.2.2
  exact ⟨F,f,U,V,il.trans lu,uf.trans sdiff_subset,vf.trans sdiff_subset,
    disjoint_union_right.mpr ⟨(sdiff_disjoint.mono_left uf).symm,
      (sdiff_disjoint.mono_left vf).symm⟩,a,b,part.1,cu,cv⟩

set_option maxHeartbeats 450000 in
theorem complete {a0 a1 a2 a3 : ℕ} (hp : P7 H) (hr : Resiste H (T+1))
    (ha : A∈H) (ka : A.card=k) (ay : A ⊆ Y) (cy : Y.card=k+T+t)
    (esc : ∀ F ∈ H, Disjoint F I → (F \ Y).card ≤ w)
    (f : F ∈ H) (iu : I ⊆ U) (ua : U ⊆ A) (vy : V ⊆ Y \ A) (di : Disjoint F (U ∪ V))
    (i0 : I.card ≤ a0) (cu : a0+a1=U.card) (sum : a0+a1+a2+a3=k)
    (q : vq ≤ w) (s : vs ≤ w) (final : a2+a3+V.card+vq+vs ≤ T)
    (cap02 : a0+a2+c2 ≤ T) (cap13 : a1+a3+c2+(w-vs) ≤ T)
    (cap03 : a0+a3+c3+(F \ Y).card ≤ T)
    (cap12 : a1+a2+c3+(F \ Y).card+(w-vq) ≤ T)
    (space : T+t ≤ V.card+c2+c3) : False := by
  obtain ⟨A0,ia0,a0u,sz0⟩ := exists_subsuperset_card_eq (n:=a0) iu i0 (by omega)
  have ca := card_sdiff_add_card_eq_card ua
  obtain ⟨A2,a2u,sz2⟩ := exists_subset_card_eq (s:=A \ U) (n:=a2) (by omega)
  let A1 := U \ A0
  let A3 := (A \ U) \ A2
  have sz1 : A1.card=a1 := by unfold A1; rw [card_sdiff_of_subset a0u]; omega
  have sz3 : A3.card=a3 := by unfold A3; rw [card_sdiff_of_subset a2u]; omega
  have ys := card_sdiff_add_card_eq_card ay
  have ys' := card_sdiff_add_card_eq_card vy
  obtain ⟨T2,T3,part,ct2,ct3⟩ := split (a:=c2) (b:=c3) ((Y \ A) \ V) (by omega)
  have ac : A ⊆ A0 ∪ A1 ∪ A2 ∪ A3 := by
    intro x h
    simp only [A1,A3,mem_union,mem_sdiff]
    tauto
  have yc : Y \ A ⊆ V ∪ T2 ∪ T3 := by
    intro x h
    have hv := @part x
    simp only [mem_union,mem_sdiff] at h hv ⊢
    tauto
  have d : Disjoint F (A0 ∪ A1 ∪ V) := by
    unfold A1
    rw [union_sdiff_of_subset a0u]
    exact di
  exact finish hp hr ha esc f d ia0 ac yc q s
    (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms first
#print axioms complete
end ThreeStars
