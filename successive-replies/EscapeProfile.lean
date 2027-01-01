import EscapeBoard

/-!
Sharp rounding for the balanced partition used in the three successive vetoes.
Research directed by Fernando Moreno Ruiz.
-/
namespace Escape
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r s t T k c : ℕ} {A Y : Finset α}

def rounding (k : ℕ) := if k%4 = 0 then 0 else if k%2 = 0 then 2 else 3

set_option maxHeartbeats 1500000 in
theorem sizes {N : ℕ} (p1 : k+rounding k+2*r ≤ 2*T)
    (p2 : k+rounding k+4*s ≤ 2*T) (p3 : k+rounding k+4*t ≤ 2*T)
    (room : 3*k+2*N+2*r+4*s+4*t+rounding k ≤ 6*T) :
    ∃ a b d e l m n : ℕ, a+b+d+e=k ∧ N ≤ l+m+n ∧
      a+b+l+r ≤ T ∧ d+e+l+r ≤ T ∧
      a+d+m+2*s ≤ T ∧ b+e+m+2*s ≤ T ∧
      a+e+n+2*t ≤ T ∧ b+d+n+2*t ≤ T := by
  let a := (k+3)/4
  let b := (k+2)/4
  let d := (k+1)/4
  let e := k/4
  refine ⟨a,b,d,e,T-(a+b+r),T-(a+d+2*s),T-(max (a+e) (b+d)+2*t),?_⟩
  have bal : a+b+d+e=k ∧ d+e ≤ a+b ∧ b+e ≤ a+d ∧
      2*((a+b)+(a+d)+max (a+e) (b+d)) = 3*k+rounding k ∧
      2*(a+b) ≤ k+rounding k ∧ 2*(a+d) ≤ k+rounding k ∧
      2*max (a+e) (b+d) ≤ k+rounding k := by
    unfold a b d e rounding
    split_ifs <;> omega
  obtain ⟨ka,de,be,bud,c1,c2,c3⟩ := bal
  have cm : a+b+r ≤ T := by omega
  have cn : a+d+2*s ≤ T := by omega
  have co : max (a+e) (b+d) + 2*t ≤ T := by omega
  exact ⟨ka,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem boardFlexible (ak : A.card=k) (ay : A ⊆ Y)
    (p1 : k+rounding k+2*r ≤ 2*T)
    (p2 : k+rounding k+4*s ≤ 2*T) (p3 : k+rounding k+4*t ≤ 2*T)
    (room : k+2*Y.card+2*r+4*s+4*t+rounding k ≤ 6*T) :
    ∃ M : Board α, M.Covers A Y ∧ M.Fits T r s t := by
  have sy := card_sdiff_of_subset ay
  have ale := card_le_card ay
  obtain ⟨a,b,d,e,l,m,n,ka,ky,c01,c23,c02,c13,c03,c12⟩ :=
    sizes (N:=(Y \ A).card) p1 p2 p3 (by omega)
  obtain ⟨U0,h0,k0⟩ := exists_subset_card_eq (s:=A) (n:=a) (by omega)
  have f0 := card_sdiff_of_subset h0
  obtain ⟨U1,h1,k1⟩ := exists_subset_card_eq (s:=A \ U0) (n:=b) (by omega)
  have f1 := card_sdiff_of_subset h1
  obtain ⟨U2,h2,k2⟩ := exists_subset_card_eq (s:=(A \ U0) \ U1) (n:=d) (by omega)
  let U3 := ((A \ U0) \ U1) \ U2
  have k3 : U3.card=e := by unfold U3; rw [card_sdiff_of_subset h2]; omega
  have cA : A ⊆ U0 ∪ U1 ∪ U2 ∪ U3 := by
    intro x h
    simp only [U3,mem_union,mem_sdiff]
    tauto
  obtain ⟨L,V3,hL,cl,kV3⟩ := split (r:=l+m) (s:=n) (Y \ A) (by omega)
  obtain ⟨V1,V2,hV,kV1,kV2⟩ := split (r:=l) (s:=m) L cl
  have cY : Y \ A ⊆ V1 ∪ V2 ∪ V3 :=
    hL.trans (union_subset_union hV (Subset.refl V3))
  refine ⟨⟨U0,U1,U2,U3,V1,V2,V3⟩,⟨cA,cY⟩,?_⟩
  simp only [Board.Fits,Board.x01,Board.x23,Board.x02,Board.x13,Board.x03,Board.x12]
  have b01 := tresCard U0 U1 V1
  have b23 := tresCard U2 U3 V1
  have b02 := tresCard U0 U2 V2
  have b13 := tresCard U1 U3 V2
  have b03 := tresCard U0 U3 V3
  have b12 := tresCard U1 U2 V3
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem board (tk : T ≤ k) (ak : A.card=k) (ay : A ⊆ Y)
    (cy : Y.card ≤ k+T+c) (room : 3*k+2*c+2*r+4*s+4*t+rounding k ≤ 4*T) :
    ∃ M : Board α, M.Covers A Y ∧ M.Fits T r s t :=
  boardFlexible ak ay (by omega) (by omega) (by omega) (by omega)

theorem profile (hp : P7 H) (hr : Resiste H (T+1)) (tk : T ≤ k)
    (ha : A ∈ H) (ak : A.card=k) (ay : A ⊆ Y) (cy : Y.card ≤ k+T+c)
    (room : 3*k+2*c+2*r+4*s+4*t+rounding k ≤ 4*T) :
    ∃ M : Board α, M.Covers A Y ∧ M.Fits T r s t ∧
      (∃ X ∈ ({M.x01,M.x23} : Finset (Finset α)), X.card+r ≤ T ∧
        ∀ B ∈ Replies H X, Next H (Live H A Y M) s t B) ∧
      Game H (Live H A Y M) r s t := by
  obtain ⟨M,cover,fit⟩ := board tk ak ay cy room
  exact ⟨M,cover,fit,uniformOrientation hp hr ha cover fit,liveGame hp hr ha cover fit⟩

theorem exterior (hp : P7 H) (hr : Resiste H (T+1)) (tk : T ≤ k)
    (ha : A ∈ H) (ak : A.card=k) (ay : A ⊆ Y) (cy : Y.card ≤ k+T+c)
    (room : 3*k+2*c+2*r+4*s+4*t+rounding k ≤ 4*T) :
    Game H (Common Y) r s t := by
  obtain ⟨_,_,_,_,g⟩ := profile hp hr tk ha ak ay cy room
  exact mono g (fun _ _ _ a => common a)

theorem criterion (hp : P7 H) (hr : Resiste H (T+1)) (tk : T ≤ k)
    (ha : A ∈ H) (ak : A.card=k) (ay : A ⊆ Y) (cy : Y.card ≤ k+T+c)
    (cheap : ¬ Game H (Common Y) r s t) :
    4*T < 3*k+2*c+2*r+4*s+4*t+rounding k :=
  lt_of_not_ge (fun room => cheap (exterior hp hr tk ha ak ay cy room))

#print axioms profile
#print axioms exterior
#print axioms criterion
end Escape
