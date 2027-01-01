import EscapeOpposite

/- The argument of EscapeProfile.sizes is used here with arbitrary
integer reserves in the last two matchings. The new asymmetric costs
are balanced by increasing one anchor class or its other three classes.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Review
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r s t v u k c T L : ℕ} {F A Y Z X U V : Finset α}

set_option maxHeartbeats 1500000 in
theorem flexSizes {N : ℕ} (p1 : k+rounding k+2*r ≤ 2*T)
    (p2 : k+rounding k+2*s+2*u ≤ 2*T) (p3 : k+rounding k+2*t+2*u ≤ 2*T)
    (room : 3*k+2*N+2*r+2*s+2*t+rounding k ≤ 6*T) :
    ∃ a b d e l m n : ℕ, a+b+d+e=k ∧ N ≤ l+m+n ∧ u ≤ m ∧ u ≤ n ∧
      a+b+l+r ≤ T ∧ d+e+l+r ≤ T ∧
      a+d+m+s ≤ T ∧ b+e+m+s ≤ T ∧
      a+e+n+t ≤ T ∧ b+d+n+t ≤ T := by
  let a := (k+3)/4
  let b := (k+2)/4
  let d := (k+1)/4
  let e := k/4
  refine ⟨a,b,d,e,T-(a+b+r),T-(a+d+s),T-(max (a+e) (b+d)+t),?_⟩
  have bal : a+b+d+e=k ∧ d+e ≤ a+b ∧ b+e ≤ a+d ∧
      2*((a+b)+(a+d)+max (a+e) (b+d)) = 3*k+rounding k ∧
      2*(a+b) ≤ k+rounding k ∧ 2*(a+d) ≤ k+rounding k ∧
      2*max (a+e) (b+d) ≤ k+rounding k := by
    unfold a b d e rounding
    split_ifs <;> omega
  obtain ⟨ka,de,be,bud,c1,c2,c3⟩ := bal
  have cm : a+b+r ≤ T := by omega
  have cn : a+d+s ≤ T := by omega
  have co : max (a+e) (b+d) + t ≤ T := by omega
  exact ⟨ka,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩


def Staged (M : Board α) (A Y : Finset α) (T v s t : ℕ) : Prop :=
  M.x01.card+v+s ≤ T ∧ M.x23.card+v+t ≤ T ∧
  ∀ q z : ℕ, q+z=2*(s+t) → ∃ N : Board α, N.Covers A Y ∧
    N.x01=M.x01 ∧ N.x23=M.x23 ∧ N.x02.card+s+q ≤ T ∧ N.x13.card+t+q ≤ T ∧
    N.x03.card+s+z ≤ T ∧ N.x12.card+t+z ≤ T

set_option maxHeartbeats 1800000 in
theorem adaptiveBoard {s₀ t₀ : ℕ} (ay : A ⊆ Y) (hs : s₀ ≤ s) (ht : t₀ ≤ t)
    (base : (t-s)+3*(s-t) ≤ A.card)
    (a1 : A.card+3+2*v+s+t ≤ 2*T)
    (a2 : A.card+3+s+t+4*(s₀+t₀) ≤ 2*T)
    (sum : A.card+2*Y.card+2*v+3*(s+t)+4*(s₀+t₀)+3 ≤ 6*T) :
    ∃ M : Board α, Staged M A Y T v s₀ t₀ := by
  let d := s-t
  let e := t-s
  let K := A.card-e-3*d
  have bal : s+e=t+d := by unfold e d; omega
  have a : K+e+3*d=A.card := by unfold K d e; omega
  have rd : rounding K ≤ 3 := by unfold rounding; split_ifs <;> omega
  have sy := card_sdiff_of_subset ay
  have ale := card_le_card ay
  obtain ⟨i,j,h,w,l,m,n,ka,ky,mb,nb,c01,c23,c02,c13,c03,c12⟩ :=
    flexSizes (N:=(Y \ A).card) (k:=K) (r:=v+s+d+e) (s:=s+d+e+s₀+t₀) (t:=s+d+e+s₀+t₀) (u:=s₀+t₀)
      (T:=T) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨U0,h0,k0⟩ := exists_subset_card_eq (s:=A) (n:=i+e) (by omega)
  have f0 := card_sdiff_of_subset h0
  obtain ⟨U1,h1,k1⟩ := exists_subset_card_eq (s:=A \ U0) (n:=j+d) (by omega)
  have f1 := card_sdiff_of_subset h1
  obtain ⟨U2,h2,k2⟩ := exists_subset_card_eq (s:=(A \ U0) \ U1) (n:=h+d) (by omega)
  let U3 := ((A \ U0) \ U1) \ U2
  have k3 : U3.card=w+d := by unfold U3; rw [card_sdiff_of_subset h2]; omega
  have cA : A ⊆ U0 ∪ U1 ∪ U2 ∪ U3 := by
    intro x g
    simp only [U3,mem_union,mem_sdiff]
    tauto
  obtain ⟨V1,W,cov,vl,wn⟩ := Escape.split (r:=l) (s:=m+n) (Y \ A) (by omega)
  let M : Board α := ⟨U0,U1,U2,U3,V1,∅,∅⟩
  have b01 := tresCard U0 U1 V1
  have b23 := tresCard U2 U3 V1
  refine ⟨M,?_,?_,?_⟩
  · simp only [M,Board.x01]
    omega
  · simp only [M,Board.x23]
    omega
  intro q z qz
  obtain ⟨V2,V3,hV,kV2,kV3⟩ := Escape.split (r:=m+s₀+t₀-q) (s:=n+s₀+t₀-z) W (by omega)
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

#print axioms adaptiveBoard
end Escape.Review
