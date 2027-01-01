import ReviewAnchored

/- Based on the prescribed halves in EscapeHalf. The winning side works
for every enlargement and every subsequent division of the budget.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Review
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r s t v u k c T L : ℕ} {F A Y Z X U V : Finset α}
variable {D I W : Finset α} {b : ℕ}

theorem smaller (inc : W ⊆ Y) (gain : Side H A Y X U V T b) :
    Side H A W X U V T b := by
  intro i j ij
  obtain ⟨N,q,z,sum,⟨cov,cv⟩,f,g,h1,h2,h3,h4,qi,zj,all⟩ := gain i j ij
  refine ⟨N,q,z,sum,⟨cov,(sdiff_subset_sdiff inc (Subset.refl A)).trans cv⟩,
    f,g,h1,h2,h3,h4,qi,zj,?_⟩
  intro F h S s
  obtain ⟨G,⟨e,l⟩,d⟩ := all F h S s
  refine ⟨G,⟨e,?_⟩,d⟩
  intro B a
  obtain ⟨R,⟨r,⟨Q,hQ,x,xd,y,hy,rest⟩⟩,rd⟩ := l B a
  obtain ⟨yr,ny⟩ := mem_sdiff.mp hy
  exact ⟨R,⟨r,Q,hQ,x,xd,y,mem_sdiff.mpr ⟨yr,fun yw => ny (inc yw)⟩,rest⟩,rd⟩

set_option maxHeartbeats 1500000 in
theorem splitHalves (hp : P7 H) (hr : Resiste H (T+1)) (d : D ∈ H) (dk : D.card=k)
    (id' : I ⊆ D) (ci : I.card=(k+1)/2) (dy : D ⊆ Y)
    (room : Y.card+2*b+1 ≤ 2*T) (range : k+2+4*b ≤ 2*T) :
    Side H D Y I (D \ I) I T b ∨ Side H D Y I (D \ I) (D \ I) T b := by
  have kd := card_le_card dy
  have ky := card_sdiff_of_subset dy
  have kj := card_sdiff_of_subset id'
  obtain ⟨A0,h0,c0⟩ := exists_subset_card_eq (s:=I) (n:=(I.card+1)/2) (by omega)
  obtain ⟨A2,h2,c2⟩ := exists_subset_card_eq (s:=D \ I)
    (n:=((D \ I).card+1)/2) (by omega)
  let A1 := I \ A0
  let A3 := (D \ I) \ A2
  have c1 : A1.card=I.card-A0.card := card_sdiff_of_subset h0
  have c3 : A3.card=(D \ I).card-A2.card := card_sdiff_of_subset h2
  have eq1 : A0 ∪ A1 = I := union_sdiff_of_subset h0
  have eq2 : A2 ∪ A3 = D \ I := union_sdiff_of_subset h2
  let m := max (A0.card+A2.card) (A1.card+A3.card)
  let n := max (A0.card+A3.card) (A1.card+A2.card)
  have mn : m+n ≤ k+1 ∧ 2*m ≤ k+2 ∧ 2*n ≤ k+1 := by unfold m n; omega
  apply flexChoice hp hr d
  intro q z eq
  have cm : m+q ≤ T := by omega
  have cn : n+z ≤ T := by omega
  obtain ⟨V2,V3,cp,cv2,cv3⟩ :=
    Escape.split (Y \ D) (r:=T-(m+q)) (s:=T-(n+z)) (by omega)
  let M : Board α := ⟨A0,A1,A2,A3,∅,V2,V3⟩
  have cA : D ⊆ A0 ∪ A1 ∪ A2 ∪ A3 := by
    rw [union_assoc (A0 ∪ A1),eq1,eq2,union_sdiff_of_subset id']
  have cover : M.Covers D Y := ⟨cA,by simpa [M] using cp⟩
  have e1 : M.x01 = I := by simp [M,Board.x01,eq1]
  have e2 : M.x23 = D \ I := by simp [M,Board.x23,eq2]
  refine ⟨M,cover,e1,e2,?_⟩
  have b02 := tresCard A0 A2 V2
  have b13 := tresCard A1 A3 V2
  have b03 := tresCard A0 A3 V3
  have b12 := tresCard A1 A2 V3
  simp only [M,Board.x02,Board.x13,Board.x03,Board.x12]
  unfold m at cm cv2
  unfold n at cn cv3
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem frozenSide (hp : P7 H) (hr : Resiste H (T+1)) (d : D ∈ H) (dk : D.card=k)
    (id' : I ⊆ D) (ci : I.card=(k+1)/2) (dy : D ⊆ Y)
    (room : Y.card+2*v+2*b+1 ≤ 2*T) (range : k+2+4*b ≤ 2*T) :
    ∃ X : Finset α, (X=I ∨ X=D \ I) ∧ X ⊆ D ∧ X.card ≤ (k+1)/2 ∧
      ∀ W : Finset α, W.card ≤ v → Side H D (Y ∪ W) I (D \ I) X T b := by
  suffices (∀ W : Finset α, W.card ≤ v → Side H D (Y ∪ W) I (D \ I) I T b) ∨
      (∀ W : Finset α, W.card ≤ v → Side H D (Y ∪ W) I (D \ I) (D \ I) T b) by
    rcases this with left|right
    · exact ⟨I,.inl rfl,id',ci.le,left⟩
    exact ⟨D \ I,.inr rfl,sdiff_subset,by rw [card_sdiff_of_subset id']; omega,right⟩
  by_contra no
  push Not at no
  obtain ⟨⟨U,hu,l⟩,⟨V,hv,r⟩⟩ := no
  have more : Y ⊆ Y ∪ U ∪ V := subset_union_left.trans subset_union_left
  have big := tresCard Y U V
  rcases splitHalves hp hr d dk id' ci (dy.trans more) (by omega) range with a|a
  · exact l (smaller subset_union_left a)
  exact r (smaller (union_subset more subset_union_right) a)

#print axioms splitHalves
#print axioms frozenSide
end Escape.Review
