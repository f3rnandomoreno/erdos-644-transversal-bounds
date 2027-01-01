import ReviewChoice

/- A winning side precedes the choice of the division. Once the division
has been chosen, a single board applies to all the replies to that side.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Review
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r s t v u k c T L : ℕ} {F A Y Z X U V : Finset α}
variable {b : ℕ}

set_option maxHeartbeats 1500000 in
theorem anchoredBoard (tk : T ≤ k) (ak : A.card=k) (ay : A ⊆ Y)
    (ny : Y.card ≤ k+T+c) (room : 3*k+2*c+2*r+4*b+rounding k ≤ 4*T) :
    ∃ X U : Finset α, X.card+r ≤ T ∧ U.card+r ≤ T ∧ Flexible A Y X U T b := by
  have sy := card_sdiff_of_subset ay
  have ale := card_le_card ay
  obtain ⟨i,j,h,w,l,m,n,ka,ky,mb,nb,c01,c23,c02,c13,c03,c12⟩ :=
    flexSizes (N:=(Y \ A).card) (k:=k) (r:=r) (s:=b) (t:=b) (u:=b)
      (T:=T) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨U0,h0,k0⟩ := exists_subset_card_eq (s:=A) (n:=i) (by omega)
  have f0 := card_sdiff_of_subset h0
  obtain ⟨U1,h1,k1⟩ := exists_subset_card_eq (s:=A \ U0) (n:=j) (by omega)
  have f1 := card_sdiff_of_subset h1
  obtain ⟨U2,h2,k2⟩ := exists_subset_card_eq (s:=(A \ U0) \ U1) (n:=h) (by omega)
  let U3 := ((A \ U0) \ U1) \ U2
  have k3 : U3.card=w := by unfold U3; rw [card_sdiff_of_subset h2]; omega
  have cA : A ⊆ U0 ∪ U1 ∪ U2 ∪ U3 := by
    intro x g
    simp only [U3,mem_union,mem_sdiff]
    tauto
  obtain ⟨V1,W,cov,vl,wn⟩ := Escape.split (r:=l) (s:=m+n) (Y \ A) (by omega)
  have b01 := tresCard U0 U1 V1
  have b23 := tresCard U2 U3 V1
  refine ⟨U0 ∪ U1 ∪ V1,U2 ∪ U3 ∪ V1,by omega,by omega,?_⟩
  intro q z qz
  obtain ⟨V2,V3,hV,kV2,kV3⟩ := Escape.split (r:=m+b-q) (s:=n+b-z) W (by omega)
  have cY : Y \ A ⊆ V1 ∪ V2 ∪ V3 := by
    rw [union_assoc]
    exact cov.trans (union_subset_union (Subset.refl _) hV)
  refine ⟨⟨U0,U1,U2,U3,V1,V2,V3⟩,⟨cA,cY⟩,rfl,rfl,?_⟩
  simp only [Board.x02,Board.x13,Board.x03,Board.x12]
  have b02 := tresCard U0 U2 V2
  have b13 := tresCard U1 U3 V2
  have b03 := tresCard U0 U3 V3
  have b12 := tresCard U1 U2 V3
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem anchoredAll (hp : P7 H) (hr : Resiste H (T+1)) (tk : T ≤ k)
    (ha : A ∈ H) (ak : A.card=k) (ay : A ⊆ Y) (ny : Y.card ≤ k+T+c)
    (room : 3*k+2*c+2*r+4*b+rounding k ≤ 4*T) :
    (∃ X U V : Finset α, (V=X ∨ V=U) ∧ V.card+r ≤ T ∧ Side H A Y X U V T b) ∧
    Resiste {F | F ∈ H ∧ AllSplits H Y b F} (r+1) := by
  obtain ⟨X,U,x,u,ok⟩ := anchoredBoard tk ak ay ny room
  have win : ∃ V : Finset α, (V=X ∨ V=U) ∧ V.card+r ≤ T ∧ Side H A Y X U V T b := by
    rcases flexChoice hp hr ha ok with left|right
    · exact ⟨X, .inl rfl,x,left⟩
    exact ⟨U, .inr rfl,u,right⟩
  obtain ⟨V,e,c,side⟩ := win
  refine ⟨⟨X,U,V,e,c,side⟩,?_⟩
  intro Z z
  obtain ⟨F,f,dis⟩ := hr (V ∪ Z) (by have := card_union_le V Z; omega)
  obtain ⟨dv,dz⟩ := disjoint_union_right.mp dis
  exact ⟨F,⟨f,plain side ⟨f,dv⟩⟩,dz⟩

#print axioms anchoredBoard
#print axioms anchoredAll
end Escape.Review
