import EscapeHalf
import Simultaneous

/-!
A single live four-row frame carries all the successive exterior
costs, with one first half chosen before the allowed enlargements.
Research directed by Fernando Moreno Ruiz.
-/
namespace Escape
open Finset Cobertura Seis CrossTraces
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {T u v k : ℕ} {D A I L Y : Finset α} {R : Lista α}

def Continuations (H : Set (Finset α)) (D Y S : Finset α) (T u v : ℕ) :=
  ∀ W : Finset α, W.card ≤ v → ∃ M : Board α, M.Covers D (Y ∪ W) ∧ M.Fits T 0 u u ∧
    ∀ F ∈ Contact.avoiding H S, Next H (Live H D (Y ∪ W) M) u u F

theorem linked (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (mn : Minima H R)
    (a : A∈H) (d : D∈H) (far : (A ∩ D).card+T ≤ k)
    (ia : I ⊆ A) (ci : I.card=(k+1)/2) (ld : L ⊆ D) (cl : L.card=(k+1)/2)
    (dy : D ⊆ Y) (room : Y.card+2*v+4*u+1 ≤ 2*T) :
    ∃ X : Finset α, (X=L ∨ X=D \ L) ∧
    ∃ J ⊆ (D \ A) \ X, J.card=T-(k+1)/2 ∧
    ∃ K : Frame α, K.a = A ∧ K.d = D ∧ Disjoint K.b I ∧ Disjoint K.c (A \ I) ∧
      J ⊆ D \ FocusBridge.base K ∧ SpreadBridge.Joint H K k T ∧
      (∃ S, (D ∩ FocusBridge.base K) ∪ X ⊆ S ∧ S ⊆ D ∧ S.card = (3*k+3)/4) ∧
      ∀ S, (D ∩ FocusBridge.base K) ∪ X ⊆ S → S ⊆ D → S.card = (3*k+3)/4 →
        Simultaneous.Conclusion H K S k T (quad R).card ∧ Continuations H D Y S T u v := by
  have dk := un D d
  obtain ⟨X,p,xd,cx,all⟩ := stable hp hr d dk ld cl dy room
  have da := card_sdiff_add_card_inter D A
  rw [inter_comm D A] at da
  have bound := card_sdiff_add_card_inter (D \ A) X
  have cap : ((D \ A) ∩ X).card ≤ X.card := card_le_card inter_subset_right
  obtain ⟨J,sub,cj⟩ := exists_subset_card_eq (s:=(D \ A) \ X)
    (n:=T-(k+1)/2) (by omega)
  have ja : J ⊆ D \ A := sub.trans sdiff_subset
  obtain ⟨K,ka,kd,bl,cr,jx,joint,_,full⟩ :=
    CommonBridge.prescribed hp hr un margin tk mn a d ia ci ja cj
  refine ⟨X,p,J,sub,cj,K,ka,kd,bl,cr,jx,joint,?_,?_⟩
  · have sup : (D ∩ FocusBridge.base K) ∪ X ⊆ D \ J := by
      intro x hx
      have j1 := @jx x
      have j2 := @sub x
      have xi := @xd x
      simp only [mem_sdiff,mem_union,mem_inter] at j1 j2 hx ⊢
      tauto
    have count := card_le_card sup
    rw [card_sdiff_of_subset (ja.trans sdiff_subset)] at count
    exact exists_subsuperset_card_eq (n:=(3*k+3)/4) (sup.trans sdiff_subset)
      (by omega) (by omega)
  intro S hs sd cs
  have low : K.d ∩ FocusBridge.base K ⊆ S := by
    rw [kd]
    exact subset_union_left.trans hs
  have sd' : S ⊆ K.d := by rwa [kd]
  have orig := full S low sd' cs
  refine ⟨Simultaneous.assemble hp hr un (by omega) mn joint orig,?_⟩
  intro W w
  obtain ⟨M,cover,fit,_,gain⟩ := all W w
  exact ⟨M,cover,fit,fun F h => gain F ⟨h.1,h.2.mono_right (subset_union_right.trans hs)⟩⟩

theorem every (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (mn : Minima H R)
    (d : D∈H) (dy : D ⊆ Y) (room : Y.card+2*v+4*u+1 ≤ 2*T) :
    ∃ K : Frame α, K.d = D ∧ SpreadBridge.Joint H K k T ∧
    ∃ S : Finset α, S ⊆ D ∧ S.card = (3*k+3)/4 ∧
      Simultaneous.Conclusion H K S k T (quad R).card ∧ Continuations H D Y S T u v := by
  obtain ⟨A,a,far⟩ := Spreading.distant hr un tk d
  rw [inter_comm D A] at far
  obtain ⟨I,ia,ci⟩ := exists_subset_card_eq (s:=A) (n:=(k+1)/2) (by rw [un _ a]; omega)
  obtain ⟨L,ld,cl⟩ := exists_subset_card_eq (s:=D) (n:=(k+1)/2) (by rw [un _ d]; omega)
  obtain ⟨_,_,_,_,_,K,_,kd,_,_,_,joint,⟨S,low,sub,size⟩,full⟩ :=
    linked hp hr un margin tk mn a d far ia ci ld cl dy room
  exact ⟨K,kd,joint,S,sub,size,full S low sub size⟩

theorem zero (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k)
    (rows : ∀ i, R i ∈ H) (low : ∀ x, (occ R x).card ≤ 3)
    (d : D∈H) (dy : D ⊆ Y) (room : Y.card+2*v+4*u+1 ≤ 2*T) :
    ∃ K : Frame α, K.d = D ∧ SpreadBridge.Joint H K k T ∧
    ∃ S : Finset α, S ⊆ D ∧ S.card = (3*k+3)/4 ∧
      Simultaneous.Conclusion H K S k T 0 ∧ Continuations H D Y S T u v := by
  have eq : quad R = ∅ := by
    ext x
    have := low x
    simp only [es_quad,notMem_empty,iff_false]
    omega
  have mn : Minima H R := by
    refine ⟨⟨rows,fun x => (low x).trans (by omega)⟩,?_⟩
    intro P _
    rw [eq,card_empty]
    omega
  simpa only [eq,card_empty] using every hp hr un margin tk mn d dy room

#print axioms linked
#print axioms every
#print axioms zero
end Escape
