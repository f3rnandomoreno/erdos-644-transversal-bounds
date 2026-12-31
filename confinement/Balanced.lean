import Confinement

/-!
For the small-margin result start with the balanced partition of Spreading.
The initial rows need not satisfy the contact cap of Confinement.outside.
-/
namespace Balanced
open Finset Cobertura Seis Confinement
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B U V W J : Finset α} {k T ρ s l h : ℕ}

variable (p : Scope H A k T ρ s l h)
include p

/-- Count the part of the common intersection outside A.
At most ρ of those points are beyond B. -/
theorem shared (a : A ∈ H) (b : B ∈ H) (ab : (A ∩ B).card + T ≤ k)
    (u : U ∈ H) (v : V ∈ H) (tri : Disjoint V (A ∩ U)) (sub : J ⊆ B \ A)
    (cj : l ≤ J.card) (uj : Disjoint U J) (vj : Disjoint V J) (room : T+2*ρ ≤ k) :
    ∃ P, P ⊆ B \ A ∧ P ⊆ U ∧ P ⊆ V ∧ P.card=l := by
  let L := (U ∩ V) \ A
  let X := A ∪ U ∪ V ∪ B
  have cap : X.card ≤ k+T+ρ := p.four u v b tri
  have ka := p.un A a
  have kb := p.un B b
  have ku := p.un U u
  have kv := p.un V v
  have d : Disjoint (A ∪ U ∪ V) J := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨(sdiff_disjoint.mono_left sub).symm,uj⟩,vj⟩
  have big := card_le_card (show A ∪ U ∪ V ∪ J ⊆ X from
    union_subset_union (Subset.refl _) (sub.trans sdiff_subset))
  rw [card_union_of_disjoint d] at big
  have z : Disjoint (U ∩ V) A := by
    refine disjoint_left.mpr ?_
    intro x e xa
    exact disjoint_left.mp tri (mem_inter.mp e).2 (mem_inter.mpr ⟨xa,(mem_inter.mp e).1⟩)
  have eql : L = U ∩ V := sdiff_eq_self_of_disjoint z
  have mass : (U ∪ V).card ≤ (A ∪ U ∪ V).card := card_le_card
    (union_subset_union subset_union_right (Subset.refl _))
  have count := card_union_add_card_inter U V
  have exc : (L \ B) ⊆ X \ (A ∪ B) := by
    intro x hx
    simp only [X,L,mem_inter,mem_union,mem_sdiff] at hx ⊢
    grind
  have ext := card_le_card exc
  have first := card_union_add_card_inter A B
  have xb : A ∪ B ⊆ X :=
    union_subset ((subset_union_left.trans subset_union_left).trans subset_union_left)
      subset_union_right
  have last := card_sdiff_add_card_eq_card xb
  have inside := card_sdiff_add_card_inter L B
  have el : L.card = (U ∩ V).card := congrArg card eql
  obtain ⟨P,pj,cp⟩ := exists_subset_card_eq (s := L ∩ B) (n := l) (by omega)
  refine ⟨P,?_,?_,?_,cp⟩ <;> intro x e <;> have t := pj e <;>
    simp only [L,mem_inter,mem_sdiff] at t ⊢ <;> grind

/-- Two balanced halves leave a triple with unused capacity e
satisfying 2e+5 ≤ 5h. -/
theorem triple (margin : 3*k+2 ≤ 4*T)
    (a : A ∈ H) (b : B ∈ H) (ab : (A ∩ B).card + T ≤ k) (room : T+2*ρ ≤ k) :
    ∃ W ∈ H, Disjoint W (A ∩ B) ∧ (A ∩ W).card ≤ s ∧ s ≤ (A ∩ W).card + ρ ∧
      2*(k+T+ρ)+5 ≤ 2*(A ∪ B ∪ W).card + 5*h := by
  have nb := card_sdiff_add_card_inter B A
  rw [inter_comm B] at nb
  have na := card_sdiff_add_card_inter A B
  have ka := p.un A a
  have kb := p.un B b
  have st := p.st
  have half := p.half
  have sizes := p.sizes
  have sl := p.slack
  have price := p.price
  obtain ⟨J,sub,cj⟩ := exists_subset_card_eq (s := B \ A) (n := T-(k+1)/2) (by omega)
  obtain ⟨L,la,cl⟩ := exists_subset_card_eq (s := A) (n := (k+1)/2) (by omega)
  obtain ⟨U,u,V,v,ul,vl,uj,vj,size⟩ := Spreading.spread p.hp p.hr p.un margin a la cl
    (X := J) (by omega)
  have tri : Disjoint V (A ∩ U) := disjoint_left.mpr fun x xv xe =>
    disjoint_left.mp vl xv (mem_sdiff.mpr ⟨(mem_inter.mp xe).1,
      disjoint_left.mp ul (mem_inter.mp xe).2⟩)
  obtain ⟨P,pa,pu,pv,cp⟩ := shared p a b ab u v tri sub (by omega) uj vj room
  obtain ⟨Q,qa,cq⟩ := exists_subset_card_eq (s := A \ B) (n := s) (by omega)
  obtain ⟨W,w,inc,wp⟩ := one p a (qa.trans sdiff_subset) cq cp
  have core : Disjoint W (A ∩ B) := by
    refine disjoint_left.mpr ?_
    intro x xw xab
    obtain ⟨xa,xb⟩ := mem_inter.mp xab
    exact (mem_sdiff.mp (qa (inc (mem_inter.mpr ⟨xa,xw⟩)))).2 xb
  have aw : (A ∩ W).card ≤ s := (card_le_card inc).trans cq.le
  let Y := A ∪ B ∪ W
  have cy : Y.card ≤ k+T+ρ := by
    have := p.four b w w core
    rwa [union_assoc (A ∪ B) W W, union_idempotent] at this
  refine ⟨W,w,core,aw,?_,?_⟩
  · have d : Disjoint (A ∪ W) P := disjoint_union_left.mpr
      ⟨(sdiff_disjoint.mono_left pa).symm,wp⟩
    have cut : A ∪ W ∪ P ⊆ Y := by
      intro x hx
      have m := @pa x
      simp only [mem_union,mem_sdiff,Y] at m hx ⊢
      grind
    have bound := card_le_card cut
    rw [card_union_of_disjoint d] at bound
    have kw := p.un W w
    have fill := card_union_add_card_inter A W
    have price := p.sizes
    omega
  · have hi : (U \ Y).card < h := residual p a u w aw pa pu cp wp
    have hj : (V \ Y).card < h := residual p a v w aw pa pv cp wp
    have inc' : A ∪ U ∪ V ∪ J ⊆ Y ∪ (U \ Y) ∪ (V \ Y) := by
      intro x hx
      have m := @sub x
      simp only [mem_union,mem_sdiff,Y] at m hx ⊢
      grind
    have dn : Disjoint (A ∪ U ∪ V) J := disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨(sdiff_disjoint.mono_left sub).symm,uj⟩,vj⟩
    have count := (card_le_card inc').trans (tresCard _ _ _)
    rw [card_union_of_disjoint dn] at count
    change 2*(k+T+ρ)+5 ≤ 2*Y.card + 5*h
    omega

#print axioms shared
#print axioms triple
end Balanced
