import ReviewStable
import EscapeSimultaneous

/- Direct adaptation of EscapeSimultaneous.linked by pesos_lean.
The live four-row frame is fixed before each expansion and division.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Review
open Finset Cobertura Seis CrossTraces
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {T b v k : ℕ} {D A I L Y : Finset α} {R : Lista α}

def Multi (H : Set (Finset α)) (D Y L S : Finset α) (T b v : ℕ) :=
  ∀ W : Finset α, W.card ≤ v → ∀ s t : ℕ, s+t=b →
    ∃ (N : Board α) (q z : ℕ), q+z=2*b ∧ N.Covers D (Y ∪ W) ∧
    N.x01=L ∧ N.x23=D \ L ∧ N.x02.card+q ≤ T ∧ N.x13.card+q ≤ T ∧
    N.x03.card+z ≤ T ∧ N.x12.card+z ≤ T ∧ s ≤ q ∧ t ≤ z ∧
    ∀ F ∈ Contact.avoiding H S, Next H (Live H D (Y ∪ W) N) s t F

theorem simultaneousSplits (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (mn : Minima H R)
    (a : A∈H) (d : D∈H) (far : (A ∩ D).card+T ≤ k)
    (ia : I ⊆ A) (ci : I.card=(k+1)/2) (ld : L ⊆ D) (cl : L.card=(k+1)/2)
    (dy : D ⊆ Y) (room : Y.card+2*v+2*b+1 ≤ 2*T) (range : k+2+4*b ≤ 2*T) :
    ∃ X : Finset α, (X=L ∨ X=D \ L) ∧
    ∃ J ⊆ (D \ A) \ X, J.card=T-(k+1)/2 ∧
    ∃ K : Frame α, K.a = A ∧ K.d = D ∧ Disjoint K.b I ∧ Disjoint K.c (A \ I) ∧
      J ⊆ D \ FocusBridge.base K ∧ SpreadBridge.Joint H K k T ∧
      (∃ S, (D ∩ FocusBridge.base K) ∪ X ⊆ S ∧ S ⊆ D ∧ S.card = (3*k+3)/4) ∧
      ∀ S, (D ∩ FocusBridge.base K) ∪ X ⊆ S → S ⊆ D → S.card = (3*k+3)/4 →
        Simultaneous.Conclusion H K S k T (quad R).card ∧ Multi H D Y L S T b v := by
  have dk := un D d
  obtain ⟨X,p,xd,cx,all⟩ := frozenSide hp hr d dk ld cl dy room range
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
  intro W w s t st
  obtain ⟨N,q,z,sum,cv,first,second,c02,c13,c03,c12,qs,zt,gain⟩ := all W w s t st
  exact ⟨N,q,z,sum,cv,first,second,c02,c13,c03,c12,qs,zt,
    fun F h => gain F ⟨h.1,h.2.mono_right (subset_union_right.trans hs)⟩⟩

#print axioms simultaneousSplits
end Escape.Review
