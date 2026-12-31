import CommonBridge
import Partners
import LiveGain
import ContactBridge
import FourCuts
import Reader

/-!
Theorem 1 of the accompanying paper. The four rows are chosen once.
Every extension of the veto to ceiling(3k/4) is then allowed, and all
the assertions refer to the same residual family.
Research directed by Fernando Moreno Ruiz.
-/
namespace Simultaneous
open Finset Cobertura Seis CrossTraces FocusBridge
open Contact (avoiding)
open Contact.AllRows (load)
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A D I J F G S : Finset α} {K : Frame α} {k T q : ℕ}

noncomputable def common (K : Frame α) (F G : Finset α) :=
  F ∩ G ∩ side K K.d

structure Conclusion (H : Set (Finset α)) (K : Frame α)
    (S : Finset α) (k T q : ℕ) : Prop where
  layer : CommonBridge.Layer H K S k T q ((4*T-3*k)/4)
  one : ∀ F ∈ avoiding H S,
    T + ((4*T-3*k)/2 + (dead K).card) < 2*(F ∩ side K K.d).card ∧
    2*((4*T-3*k)/2 + (dead K).card) < (F ∩ side K K.d).card
  pair : ∀ F ∈ avoiding H S, ∀ G ∈ avoiding H S,
    max ((4*T-3*k)/2 + (dead K).card + 1) q ≤ (common K F G).card ∧
    Hits H (common K F G ∪ Partners.nbr K K.d (common K F G))
  load_all : ∀ R : Lista α, (∀ i, R i ∈ avoiding H S) → k < 5*load R

theorem assemble (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) {R : Lista α} (mn : Minima H R)
    (joint : SpreadBridge.Joint H K k T)
    (small : CommonBridge.Layer H K S k T (quad R).card ((4*T-3*k)/4)) :
    Conclusion H K S k T (quad R).card := by
  have rows := joint.1
  have et := joint.2.1
  refine ⟨small,?_,?_,?_⟩
  · intro F f
    exact Partners.joint hp hr joint f.1 (small.live_input F f)
  · intro F f G g
    have low := (small.pair F f G g).2.1
    have high := LiveMinimum.shared mn rows et f.1 (small.live_input _ f)
      g.1 (small.live_input _ g)
    have cover := Partners.forward hp rows et (fourth K) f.1 (small.live_input _ f)
      g.1 ((small.live_input _ g).mono_right (Partners.sub K K.d _))
    have same : (F ∩ side K K.d) ∩ G = common K F G := by
      ext
      simp only [mem_inter,common]
      grind
    rw [same] at cover
    exact ⟨max_le low high,cover⟩
  · intro P p
    have := small.size
    exact (Contact.AllRows.higher_load hp hr un rank rows.2.2.2 small.sub (by omega) p).1

theorem main (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k)
    (a : A∈H) (d : D∈H) (ia : I ⊆ A) (ci : I.card=(k+1)/2) (jd : J ⊆ D \ A)
    (cj : J.card=T-(k+1)/2) :
    ∃ R : Lista α, Minima H R ∧
    ∃ K : Frame α, K.a = A ∧ K.d = D ∧
      Disjoint K.b I ∧ Disjoint K.c (A \ I) ∧ J ⊆ D \ FocusBridge.base K ∧
      SpreadBridge.Joint H K k T ∧
      (∃ S, K.d ∩ FocusBridge.base K ⊆ S ∧ S ⊆ K.d ∧ S.card = (3*k+3)/4) ∧
      ∀ S, K.d ∩ FocusBridge.base K ⊆ S → S ⊆ K.d → S.card = (3*k+3)/4 →
        Conclusion H K S k T (quad R).card := by
  obtain ⟨R,mn⟩ := Seis.existe hr un (by omega)
  obtain ⟨K,ka,kd,bl,cr,jx,joint,ex,all⟩ :=
    CommonBridge.prescribed hp hr un margin tk mn a d ia ci jd cj
  exact ⟨R,mn,K,ka,kd,bl,cr,jx,joint,ex,
    fun _ xs sd size => assemble hp hr un (by omega) mn joint (all _ xs sd size)⟩

/-- Compare the two bare lower bounds before any loss of private points. -/
theorem threshold (q r : ℕ) :
    r/2+1 < q + min q (r/2-r/4) ↔ r/4+2 ≤ q := by omega

#print axioms assemble
#print axioms main
#print axioms threshold
end Simultaneous
