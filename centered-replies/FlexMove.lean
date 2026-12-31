import FlexBudget

/-!
Repartitioning the anchor and the remaining core after two replies.
No disjointness assumptions on the initial cover are required.
Research directed by Fernando Moreno Ruiz.
-/
namespace FlexMove
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A Y F G A0 A1 A2 A3 T1 T2 T3 : Finset α}
variable {k T w v : ℕ}

private theorem spare (size : k+T≤Y.card) (kg : G.card=k)
    (ac : A ⊆ A0 ∪ A1 ∪ A2 ∪ A3) (yc : Y \ A ⊆ T1 ∪ T2 ∪ T3)
    (cap02 : A0.card+A2.card+T2.card ≤ T) :
    (G \ Y).card ≤ (A1 \ G).card+(A3 \ G).card+(T1 \ G).card+(T3 \ G).card := by
  let L := A0 ∪ A2 ∪ T2
  let X := A1 \ G
  let Z := A3 \ G
  let U := T1 \ G
  let V := T3 \ G
  have cov : Y \ G ⊆ L ∪ X ∪ Z ∪ U ∪ V := by
    intro x h
    have := @ac x
    have := @yc x
    simp only [L,X,Z,U,V,mem_sdiff,mem_union] at *
    grind
  have s : L.card ≤ T := (tresCard A0 A2 T2).trans cap02
  have x := card_union_le L X
  have y := card_union_le (L ∪ X) Z
  have z := card_union_le (L ∪ X ∪ Z) U
  have u := card_union_le (L ∪ X ∪ Z ∪ U) V
  have hi := card_le_card cov
  have total := card_sdiff_add_card_inter G Y
  have total' := card_sdiff_add_card_inter Y G
  rw [inter_comm Y G] at total'
  change (G \ Y).card ≤ X.card+Z.card+U.card+V.card
  omega

set_option maxHeartbeats 800000 in
theorem transfer (size : k+T≤Y.card) (kg : G.card=k)
    (pw : (F \ Y).card ≤ w) (qw : (G \ Y).card ≤ w)
    (d01 : Disjoint F (A0 ∪ A1 ∪ T1)) (d02 : Disjoint G (A0 ∪ A2 ∪ T2))
    (ac : A ⊆ A0 ∪ A1 ∪ A2 ∪ A3) (yc : Y \ A ⊆ T1 ∪ T2 ∪ T3)
    (vw : v≤w)
    (cap02 : A0.card+A2.card+T2.card ≤ T)
    (cap03 : A0.card+A3.card+T3.card+(F \ Y).card ≤ T)
    (cap12 : A1.card+A2.card+T3.card+w ≤ T)
    (cap13 : A1.card+A3.card+T2.card+(w-v) ≤ T)
    (cap23 : A2.card+A3.card+T1.card+v ≤ T) :
    ∃ B0 B1 B2 B3 V1 V2 V3 : Finset α, ∃ c03 c12 c13 c23 : ℕ,
    Disjoint F (B0 ∪ B1 ∪ V1) ∧ Disjoint G (B0 ∪ B2 ∪ V2) ∧
    A ⊆ B0 ∪ B1 ∪ B2 ∪ B3 ∧ Y \ A ⊆ V1 ∪ V2 ∪ V3 ∧
    B0.card+B3.card+V3.card+c03 ≤ T ∧ B1.card+B2.card+V3.card+c12 ≤ T ∧
    B1.card+B3.card+V2.card+c13 ≤ T ∧ B2.card+B3.card+V1.card+c23 ≤ T ∧
    Moves.Route (F \ Y) (G \ Y) w c03 c12 c13 c23 := by
  obtain ⟨a,b,e₁,e₃,ax,by',em,en,c03,c12,c13,c23,cap3,cap2,cap1,cap0,route⟩ :=
    FlexBudget.fit pw qw vw (spare size kg ac yc cap02)
  obtain ⟨X,x,cx⟩ := exists_subset_card_eq ax
  obtain ⟨Z,z,cz⟩ := exists_subset_card_eq by'
  obtain ⟨U,u,cu⟩ := exists_subset_card_eq em
  obtain ⟨V,r,cr⟩ := exists_subset_card_eq en
  have ax' := card_sdiff_add_card_eq_card (x.trans sdiff_subset)
  have by'' := card_sdiff_add_card_eq_card (z.trans sdiff_subset)
  have em' := card_sdiff_add_card_eq_card (u.trans sdiff_subset)
  have en' := card_sdiff_add_card_eq_card (r.trans sdiff_subset)
  have m := card_union_le A0 X
  have n := card_union_le A2 Z
  have o := tresCard T2 U V
  refine ⟨A0 ∪ X,A1 \ X,A2 ∪ Z,A3 \ Z,T1 \ U,T2 ∪ U ∪ V,T3 \ V,c03,c12,c13,c23,
    ?_,?_,?_,?_,by omega,by omega,by omega,by omega,route⟩
  · apply d01.mono_right
    intro j h
    have := @x j
    simp only [mem_union,mem_sdiff] at h this ⊢
    tauto
  · clear * - d02 x z u r
    simp only [disjoint_left,subset_iff,mem_sdiff,mem_union] at *
    grind
  · intro j h
    have := ac h
    simp only [mem_union,mem_sdiff] at this ⊢
    tauto
  intro j h
  have := yc h
  simp only [mem_union,mem_sdiff] at this ⊢
  tauto

#print axioms transfer
end FlexMove
