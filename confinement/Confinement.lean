import PairGap

/-!
A uniform bound on four-row unions at A gives a three-row set
that confines the whole family.
Fernando Moreno Ruiz, project lead. See the accompanying article for credits.
-/

namespace Confinement
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D U V W X Y Z J P : Finset α} {k T ρ s l h : ℕ}

/-- Only a four-row bound for one prescribed row is needed. -/
structure Scope (H : Set (Finset α)) (A : Finset α) (k T ρ s l h : ℕ) : Prop where
  un : ∀ F ∈ H, F.card = k
  hp : P7 H
  hr : Resiste H (T+1)
  four : ∀ {B C D}, B ∈ H → C ∈ H → D ∈ H →
    Disjoint C (A ∩ B) → (A ∪ B ∪ C ∪ D).card ≤ k+T+ρ
  low : k ≤ s+T
  half : 2*s ≤ k
  sizes : k+l = T+s
  price : s+k+ρ = 2*T
  interior : 2*k+2 ≤ 2*T+s ∧ k+s < 2*T
  slack : l+h+T = k+ρ
  fit : l ≤ T
  budget : 2*(l+h) ≤ T+2
  st : s ≤ T


variable (p : Scope H A k T ρ s l h)

include p

/-- A third row cannot have too many points outside a pair of small overlap. -/
theorem outside (a : A ∈ H) (u : U ∈ H) (b : B ∈ H) (au : (A ∩ U).card ≤ s) :
    (B \ (A ∪ U)).card < l+h := by
  by_contra! bad
  obtain ⟨J,sub,cj⟩ := exists_subset_card_eq
    (s := B \ (A ∪ U)) (n := l+h) bad
  have cap := p.slack
  have price := p.price
  have range := p.interior
  have reply : ∃ W ∈ H, Disjoint W (A ∩ U) ∧ Disjoint W J ∧ 2*T < (A ∪ U ∪ W).card := by
    by_cases small : (A ∩ U).card+2 ≤ s
    · have half := p.half
      exact StrictTriple.boundary J p.hp p.hr p.un a u (by omega) (by omega)
    obtain ⟨W,w,dis⟩ := p.hr ((A ∩ U) ∪ J) (by
      have := card_union_le (A ∩ U) J
      omega)
    obtain ⟨wi,wj⟩ := disjoint_union_right.mp dis
    exact ⟨W,w,wi,wj,StrictTriple.interior p.hp p.hr p.un a u w wi (by omega) (by omega)⟩
  obtain ⟨W,w,wi,wj,large⟩ := reply
  have cut : Disjoint J (A ∪ U ∪ W) := disjoint_union_right.mpr
    ⟨sdiff_disjoint.mono_left sub,wj.symm⟩
  have inc : J ∪ (A ∪ U ∪ W) ⊆ A ∪ U ∪ W ∪ B :=
    union_subset ((sub.trans sdiff_subset).trans subset_union_right) subset_union_left
  have n := card_le_card inc
  rw [card_union_of_disjoint cut] at n
  have four := p.four u w b wi
  omega


/-- Keep the contact with A in a prescribed s-set and miss the whole of J. -/
theorem one (a : A ∈ H) (pa : P ⊆ A) (cp : P.card=s) (cj : J.card=l) :
    ∃ U ∈ H, A ∩ U ⊆ P ∧ Disjoint U J := by
  have ka := p.un A a
  have eq := p.sizes
  have diff := card_sdiff_add_card_eq_card pa
  obtain ⟨U,u,du⟩ := p.hr ((A \ P) ∪ J) (by have := card_union_le (A \ P) J; omega)
  rcases disjoint_union_right.mp du with ⟨d,uj⟩
  refine ⟨U,u,?_,uj⟩
  intro x hx
  by_contra n
  exact disjoint_left.mp d (mem_inter.mp hx).2 (mem_sdiff.mpr ⟨(mem_inter.mp hx).1,n⟩)

/-- Disjoint contacts on A and the same veto J. -/
theorem select (a : A ∈ H) (cj : J.card=l) :
    ∃ U ∈ H, ∃ V ∈ H, (A ∩ U).card ≤ s ∧ (A ∩ V).card ≤ s ∧
      Disjoint U J ∧ Disjoint V J ∧ Disjoint V (A ∩ U) := by
  have ka := p.un A a
  have halves := p.half
  obtain ⟨P,pa,cp⟩ := exists_subset_card_eq (s := A) (n := s) (by omega)
  have n := card_sdiff_add_card_eq_card pa
  obtain ⟨Q,qa,cq⟩ := exists_subset_card_eq (s := A \ P) (n := s) (by omega)
  obtain ⟨U,u,up,uj⟩ := one p a pa cp cj
  obtain ⟨V,v,vq,vj⟩ := one p a (qa.trans sdiff_subset) cq cj
  have x := card_le_card up
  have y := card_le_card vq
  refine ⟨U,u,V,v,by omega,by omega,uj,vj,disjoint_left.mpr ?_⟩
  intro z zv zau
  exact (mem_sdiff.mp (qa (vq (mem_inter.mpr ⟨(mem_inter.mp zau).1,zv⟩)))).2 (up zau)

/-- At most h−1 additional points of B outside A are missing from U. -/
theorem missed (a : A ∈ H) (b : B ∈ H) (u : U ∈ H)
    (au : (A ∩ U).card ≤ s) (sub : J ⊆ B \ A) (cj : J.card=l) (uj : Disjoint U J) :
    (((B \ A) \ J) \ U).card < h := by
  have inc : (((B \ A) \ J) \ U) ∪ J ⊆ B \ (A ∪ U) := by
    intro x e
    have d := @sub x
    have n : x ∈ J → x ∈ U → False := fun zt => disjoint_left.mp uj.symm zt
    simp only [mem_sdiff,mem_union] at d e ⊢
    grind
  have dis : Disjoint (((B \ A) \ J) \ U) J := sdiff_disjoint.mono_left sdiff_subset
  have n := card_le_card inc
  rw [card_union_of_disjoint dis] at n
  have short := outside p a u b au
  omega

/-- A second veto fits in the common part of the selected replies. -/
theorem second (a : A ∈ H) (b : B ∈ H) (ab : (A ∩ B).card+T ≤ k)
    (u : U ∈ H) (v : V ∈ H) (au : (A ∩ U).card ≤ s) (av : (A ∩ V).card ≤ s)
    (sub : J ⊆ B \ A) (cj : J.card=l) (uj : Disjoint U J) (vj : Disjoint V J) :
    ∃ P, P ⊆ B \ A ∧ P ⊆ U ∧ P ⊆ V ∧ P.card=l := by
  let L := (B \ A) \ J
  have ru : (L \ U).card < h := missed p a b u au sub cj uj
  have rv : (L \ V).card < h := missed p a b v av sub cj vj
  have nb := card_sdiff_add_card_inter B A
  rw [inter_comm B] at nb
  have kb := p.un B b
  have cl : L.card + J.card = (B \ A).card := card_sdiff_add_card_eq_card sub
  have rest : L \ (U ∩ V) ⊆ (L \ U) ∪ (L \ V) := by
    intro x hx
    simp only [mem_inter,mem_union,mem_sdiff] at hx ⊢
    grind
  have n := (card_le_card rest).trans (card_union_le _ _)
  have m := card_sdiff_add_card_inter L (U ∩ V)
  have fit := p.budget
  obtain ⟨P,pj,cp⟩ := exists_subset_card_eq (s := L ∩ (U ∩ V)) (n := l) (by omega)
  exact ⟨P,(pj.trans inter_subset_left).trans sdiff_subset,
    (pj.trans inter_subset_right).trans inter_subset_left,
    (pj.trans inter_subset_right).trans inter_subset_right,cp⟩

/-- The second veto uses up l of the l+h−1 points allowed outside
A and W. Thus the original reply U contributes at most h−1 new points. -/
theorem residual (a : A ∈ H) (u : U ∈ H) (w : W ∈ H) (aw : (A ∩ W).card ≤ s)
    (pa : P ⊆ B \ A) (pu : P ⊆ U) (cp : P.card=l) (wp : Disjoint W P) :
    (U \ (A ∪ B ∪ W)).card < h := by
  have inc : (U \ (A ∪ B ∪ W)) ∪ P ⊆ U \ (A ∪ W) := by
    refine union_subset (sdiff_subset_sdiff (Subset.refl _) (union_subset_union
      subset_union_left (Subset.refl _))) ?_
    intro z zp
    exact mem_sdiff.mpr ⟨pu zp,fun e => (mem_union.mp e).elim (mem_sdiff.mp (pa zp)).2
      (disjoint_left.mp wp.symm zp)⟩
  have d : Disjoint (U \ (A ∪ B ∪ W)) P := sdiff_disjoint.mono_right
    (((pa.trans sdiff_subset).trans subset_union_right).trans subset_union_left)
  have n := card_le_card inc
  rw [card_union_of_disjoint d] at n
  have short := outside p a w u aw
  omega

/-- The union of A, B and one row W misses at most 3h−2 units of
the four-row bound. Every further row adds at most the unused amount. -/
theorem confine (a : A ∈ H) (b : B ∈ H) (ab : (A ∩ B).card + T ≤ k) :
    ∃ W ∈ H, Disjoint W (A ∩ B) ∧ (A ∩ W).card ≤ s ∧ s ≤ (A ∩ W).card + ρ ∧
      k+T+ρ+2 ≤ (A ∪ B ∪ W).card + 3*h := by
  have nb := card_sdiff_add_card_inter B A
  rw [inter_comm B] at nb
  have na := card_sdiff_add_card_inter A B
  have ka := p.un A a
  have kb := p.un B b
  have fit := p.fit
  have st := p.st
  obtain ⟨J,sub,cj⟩ := exists_subset_card_eq (s := B \ A) (n := l) (by omega)
  obtain ⟨U,u,V,v,au,av,uj,vj,tri⟩ := select p a cj
  obtain ⟨P,pa,pu,pv,cp⟩ := second p a b ab u v au av sub cj uj vj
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
    have size := PairGap.triple_lower p.hp p.hr a u v tri
    have sl := p.slack
    change k+T+ρ+2 ≤ Y.card + 3*h
    omega

#print axioms outside
#print axioms one
#print axioms select
#print axioms missed
#print axioms second
#print axioms residual
#print axioms confine

end Confinement
