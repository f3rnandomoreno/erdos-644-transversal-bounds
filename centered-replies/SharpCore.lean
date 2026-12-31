import FlexRoutes
import BalancedStart
import FlexMove

/-!
Under a small common exterior bound, the first answer must avoid
an intermediate interval of intersections with any anchored row.
Research directed by Fernando Moreno Ruiz.
-/
namespace SharpCore
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A Y F : Finset α} {k T t w e : ℕ}

set_option maxHeartbeats 850000 in
theorem exclude (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (ha : A∈H) (ay : A ⊆ Y)
    (cy : Y.card=k+T+t) (esc : ∀ F ∈ H, (F \ Y).card ≤ w) (f : F ∈ H)
    (gap : 3*k+2*t+2*w+1+e ≤ 4*T)
    (lo : k+(F \ Y).card ≤ 2*(A \ F).card+e)
    (hi : 2*(A \ F).card ≤ k+(F \ Y).card+w+2*t+e) (pos : 0 < w+e) : False := by
  let U := A \ F
  let V := (Y \ A) \ F
  have ua : U ⊆ A := sdiff_subset
  have vy : V ⊆ Y \ A := sdiff_subset
  have ka := un _ ha
  have di : Disjoint F (U ∪ V) :=
    disjoint_union_right.mpr ⟨sdiff_disjoint.symm,sdiff_disjoint.symm⟩
  have holes : (A \ F).card + ((Y \ A) \ F).card = (Y \ F).card := by
    have d : Disjoint (A \ F) ((Y \ A) \ F) :=
      (show Disjoint A (Y \ A) from sdiff_disjoint.symm).mono sdiff_subset sdiff_subset
    have eq : (A \ F) ∪ ((Y \ A) \ F) = Y \ F := by
      ext x
      have := @ay x
      simp only [mem_union,mem_sdiff]
      tauto
    rw [← card_union_of_disjoint d,eq]
  have hit := card_sdiff_add_card_inter F Y
  have rev := card_sdiff_add_card_inter Y F
  rw [inter_comm Y F] at rev
  have kf := un _ f
  have count : U.card+V.card=T+t+(F \ Y).card := by unfold U V; omega
  obtain ⟨a0,a1,a2,a3,z,v,c2,c3,choice,al,zl,total,cap23,cap02,cap13,cap03,cap12,space⟩ :=
    BalancedStart.fit tk gap (esc F f) count lo hi pos
  obtain ⟨N,nu,cn⟩ := exists_subset_card_eq (s:=U) (n:=a0+a1) (by lia)
  obtain ⟨T1,tv,ct1⟩ := exists_subset_card_eq (s:=V) (n:=z) (by lia)
  obtain ⟨A0,a0n,sz0⟩ := exists_subset_card_eq (s:=N) (n:=a0) (by lia)
  have ca := card_sdiff_add_card_eq_card (nu.trans ua)
  obtain ⟨A2,a2u,sz2⟩ := exists_subset_card_eq (s:=A \ N) (n:=a2) (by lia)
  let A1 := N \ A0
  let A3 := (A \ N) \ A2
  have sz1 : A1.card=a1 := by unfold A1; rw [card_sdiff_of_subset a0n]; lia
  have sz3 : A3.card=a3 := by unfold A3; rw [card_sdiff_of_subset a2u]; lia
  have ys := card_sdiff_add_card_eq_card ay
  have ys' := card_sdiff_add_card_eq_card (tv.trans vy)
  obtain ⟨T2,T3,part,ct2,ct3⟩ := ThreeStars.split (a:=c2) (b:=c3) ((Y \ A) \ T1) (by lia)
  have ac : A ⊆ A0 ∪ A1 ∪ A2 ∪ A3 := by
    intro x h
    simp only [A1,A3,mem_union,mem_sdiff]
    tauto
  have yc : Y \ A ⊆ T1 ∪ T2 ∪ T3 := by
    intro x h
    have hv := @part x
    simp only [mem_union,mem_sdiff] at h hv ⊢
    tauto
  have d : Disjoint F (A0 ∪ A1 ∪ T1) := by
    unfold A1
    rw [union_sdiff_of_subset a0n]
    exact di.mono_right (union_subset_union nu tv)
  have next : (A0 ∪ A2 ∪ T2).card ≤ T := (tresCard A0 A2 T2).trans (by omega)
  obtain ⟨G,g,d02⟩ := hr (A0 ∪ A2 ∪ T2) (by omega)
  obtain ⟨B0,B1,B2,B3,V1,V2,V3,c03,c12,c13,c23,df,dg,ace,yce,cp3,cp2,cp1,cp0,route⟩ :=
    FlexMove.transfer (T:=T) (by omega) (un G g) (esc _ f) (esc _ g) d d02 ac yc choice
      (by omega) (by omega) (by omega) (by omega) (by omega)
  exact FlexRoutes.finish hp hr ha esc f g df dg ace yce cp3 cp2 cp1 cp0 route

#print axioms exclude
end SharpCore
