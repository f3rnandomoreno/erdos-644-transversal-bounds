import EscapeProfile

/-!
One of two prescribed halves works against every allowed enlargement.
The winning half is chosen before the enlargement or any veto.
Research directed by Fernando Moreno Ruiz.
-/
namespace Escape
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {T u v k : ℕ} {D I Y X W : Finset α}

def Held (H : Set (Finset α)) (D Y X : Finset α) (T u : ℕ) :=
  ∃ M : Board α, M.Covers D Y ∧ M.Fits T 0 u u ∧ (M.x01=X ∨ M.x23=X) ∧
    ∀ F ∈ Replies H X, Next H (Live H D Y M) u u F

theorem shrink (inc : W ⊆ Y) (gain : Held H D Y X T u) : Held H D W X T u := by
  obtain ⟨M,⟨cov,cv⟩,fit,hx,all⟩ := gain
  refine ⟨M,⟨cov,(sdiff_subset_sdiff inc (Subset.refl D)).trans cv⟩,fit,hx,?_⟩
  intro F f A a
  obtain ⟨G,⟨g,l⟩,gd⟩ := all F f A a
  refine ⟨G,⟨g,?_⟩,gd⟩
  intro B b
  obtain ⟨R,⟨r,⟨Q,hQ,x,xd,y,hy,rest⟩⟩,rd⟩ := l B b
  obtain ⟨yr,ny⟩ := mem_sdiff.mp hy
  exact ⟨R,⟨r,Q,hQ,x,xd,y,mem_sdiff.mpr ⟨yr,fun yw => ny (inc yw)⟩,rest⟩,rd⟩

set_option maxHeartbeats 1500000 in
theorem halves (hp : P7 H) (hr : Resiste H (T+1)) (d : D ∈ H) (dk : D.card=k)
    (id' : I ⊆ D) (ci : I.card=(k+1)/2) (dy : D ⊆ Y)
    (room : Y.card+4*u+1 ≤ 2*T) :
    Held H D Y I T u ∨ Held H D Y (D \ I) T u := by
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
  have cm : m+2*u ≤ T := by omega
  have cn : n+2*u ≤ T := by omega
  obtain ⟨V2,V3,cp,cv2,cv3⟩ :=
    split (Y \ D) (r:=T-(m+2*u)) (s:=T-(n+2*u)) (by omega)
  let M : Board α := ⟨A0,A1,A2,A3,∅,V2,V3⟩
  have cA : D ⊆ A0 ∪ A1 ∪ A2 ∪ A3 := by
    rw [union_assoc (A0 ∪ A1),eq1,eq2,union_sdiff_of_subset id']
  have cover : M.Covers D Y := ⟨cA,by simpa [M] using cp⟩
  have e1 : M.x01 = I := by simp [M,Board.x01,eq1]
  have e2 : M.x23 = D \ I := by simp [M,Board.x23,eq2]
  have fit : M.Fits T 0 u u := by
    unfold Board.Fits
    rw [e1,e2]
    have b02 := tresCard A0 A2 V2
    have b13 := tresCard A1 A3 V2
    have b03 := tresCard A0 A3 V3
    have b12 := tresCard A1 A2 V3
    simp only [M,Board.x02,Board.x13,Board.x03,Board.x12]
    unfold m at cm cv2
    unfold n at cn cv3
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨X,hx,_,gain⟩ := uniformOrientation hp hr d cover fit
  simp only [mem_insert,mem_singleton,e1,e2] at hx
  rcases hx with rfl|rfl
  · exact .inl ⟨M,cover,fit,.inl e1,gain⟩
  exact .inr ⟨M,cover,fit,.inr e2,gain⟩

/-- Two incompatible answers for opposite halves can be tested together. -/
theorem stable (hp : P7 H) (hr : Resiste H (T+1)) (d : D ∈ H) (dk : D.card=k)
    (id' : I ⊆ D) (ci : I.card=(k+1)/2) (dy : D ⊆ Y)
    (room : Y.card+2*v+4*u+1 ≤ 2*T) :
    ∃ X : Finset α, (X=I ∨ X=D \ I) ∧ X ⊆ D ∧ X.card ≤ (k+1)/2 ∧
      ∀ W : Finset α, W.card ≤ v → Held H D (Y ∪ W) X T u := by
  suffices (∀ W : Finset α, W.card ≤ v → Held H D (Y ∪ W) I T u) ∨
      (∀ W : Finset α, W.card ≤ v → Held H D (Y ∪ W) (D \ I) T u) by
    rcases this with left|right
    · exact ⟨I,.inl rfl,id',ci.le,left⟩
    exact ⟨D \ I,.inr rfl,sdiff_subset,by rw [card_sdiff_of_subset id']; omega,right⟩
  by_contra no
  push Not at no
  obtain ⟨⟨U,hu,l⟩,⟨V,hv,r⟩⟩ := no
  have more : Y ⊆ Y ∪ U ∪ V := subset_union_left.trans subset_union_left
  have big := tresCard Y U V
  rcases halves (u:=u) hp hr d dk id' ci (dy.trans more) (by omega) with a|a
  · exact l (shrink subset_union_left a)
  exact r (shrink (union_subset more subset_union_right) a)

#print axioms halves
#print axioms stable
end Escape
