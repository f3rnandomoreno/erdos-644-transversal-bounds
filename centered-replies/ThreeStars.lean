import StarBlock

/-!
The three spokes from 0 all avoid a prescribed intersection.
The first reply fixes the capacities available at 23.
Research directed by Fernando Moreno Ruiz.
-/
namespace ThreeStars
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B I Y U V X Z F A0 A1 A2 A3 T1 T2 T3 : Finset α}
variable {k T t w u a b p vq vs c2 c3 : ℕ}

theorem split (E : Finset α) (h : E.card ≤ a+b) :
    ∃ U V : Finset α, E ⊆ U ∪ V ∧ U.card ≤ a ∧ V.card ≤ b := by
  obtain ⟨U,ue,cu⟩ := exists_subset_card_eq (s:=E) (n:=min a E.card) (min_le_right _ _)
  refine ⟨U,E \ U,?_,by omega,?_⟩
  · rw [union_sdiff_of_subset ue]
  rw [card_sdiff_of_subset ue]
  omega

theorem finish (hp : P7 H) (hr : Resiste H (T+1)) (ha : A∈H)
    (esc : ∀ F ∈ H, Disjoint F I → (F \ Y).card ≤ w)
    (h01 : F∈H) (d01 : Disjoint F (A0 ∪ A1 ∪ T1)) (i0 : I ⊆ A0)
    (ac : A ⊆ A0 ∪ A1 ∪ A2 ∪ A3) (yc : Y \ A ⊆ T1 ∪ T2 ∪ T3)
    (q : vq ≤ w) (s : vs ≤ w)
    (cap02 : A0.card+A2.card+T2.card ≤ T)
    (cap03 : A0.card+A3.card+T3.card+(F \ Y).card ≤ T)
    (cap12 : A1.card+A2.card+T3.card+(F \ Y).card+(w-vq) ≤ T)
    (cap13 : A1.card+A3.card+T2.card+(w-vs) ≤ T)
    (cap23 : A2.card+A3.card+T1.card+vq+vs ≤ T) : False := by
  let P := F \ Y
  obtain ⟨G,h02,d02⟩ := hr (A0 ∪ A2 ∪ T2) (by have := tresCard A0 A2 T2; omega)
  obtain ⟨L,h03,d03⟩ := hr ((A0 ∪ A3 ∪ T3) ∪ P) (by
    have := tresCard A0 A3 T3
    have := card_union_le (A0 ∪ A3 ∪ T3) P
    unfold P at *
    omega)
  obtain ⟨d03,e03⟩ := disjoint_union_right.mp d03
  have g : (G \ Y).card ≤ w := esc G h02
    (d02.mono_right (i0.trans (subset_union_left.trans subset_union_left)))
  have l : (L \ Y).card ≤ w := esc L h03
    (d03.mono_right (i0.trans (subset_union_left.trans subset_union_left)))
  obtain ⟨Q,R,gc,cq,cr⟩ := split (a:=w-vq) (b:=vq) (G \ Y) (by omega)
  obtain ⟨S,V,lc,cs,cv⟩ := split (a:=w-vs) (b:=vs) (L \ Y) (by omega)
  obtain ⟨N,h12,d12⟩ := hr ((A1 ∪ A2 ∪ T3) ∪ (P ∪ Q)) (by
    have := tresCard A1 A2 T3
    have := card_union_le (A1 ∪ A2 ∪ T3) (P ∪ Q)
    have := card_union_le P Q
    unfold P at *
    omega)
  obtain ⟨M,h13,d13⟩ := hr ((A1 ∪ A3 ∪ T2) ∪ S) (by
    have := tresCard A1 A3 T2
    have := card_union_le (A1 ∪ A3 ∪ T2) S
    omega)
  obtain ⟨O,h23,d23⟩ := hr ((A2 ∪ A3 ∪ T1) ∪ (R ∪ V)) (by
    have := tresCard A2 A3 T1
    have := card_union_le (A2 ∪ A3 ∪ T1) (R ∪ V)
    have := card_union_le R V
    omega)
  obtain ⟨d12,e12⟩ := disjoint_union_right.mp d12
  obtain ⟨d13,e13⟩ := disjoint_union_right.mp d13
  obtain ⟨d23,e23⟩ := disjoint_union_right.mp d23
  refine StarBlock.blocked hp ha h01 h02 h13 h03 h12 h23 ac yc d01 d02 d13 d03 d12 d23
    (e03.mono_right inter_subset_left) (e12.mono_right (inter_subset_left.trans subset_union_left)) ?_
  apply e23.mono_right
  intro x hx
  rcases mem_union.mp hx with g|l
  · obtain ⟨xg,xn⟩ := mem_inter.mp g
    exact mem_union_left _ ((mem_union.mp (gc xg)).resolve_left
      (fun xq => disjoint_left.mp e12 xn (mem_union_right _ xq)))
  obtain ⟨xm,xl⟩ := mem_inter.mp l
  have ly : x ∈ L \ Y := mem_sdiff.mpr ⟨xl,(mem_sdiff.mp xm).2⟩
  exact mem_union_right _ ((mem_union.mp (lc ly)).resolve_left
    (disjoint_left.mp e13 (mem_sdiff.mp xm).1))

#print axioms split
#print axioms finish
end ThreeStars
