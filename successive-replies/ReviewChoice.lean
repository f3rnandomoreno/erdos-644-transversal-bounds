import ReviewSplits
import EscapeHalf

/- The first matching stays fixed. Its two possible replies may object
to different divisions of the same total budget. The winning side is
chosen before the division, and the board before its first reply. The proof of choice uses
the four stars of EscapeBoard and the order in EscapeGame.orientation.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Review
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r s t v u k c T L : ℕ} {F A Y Z X U V : Finset α}
variable {b : ℕ} {M N : Board α}

def Flexible (A Y X U : Finset α) (T b : ℕ) :=
  ∀ q z : ℕ, q+z=2*b → ∃ N : Board α, N.Covers A Y ∧
    N.x01=X ∧ N.x23=U ∧ N.x02.card+q ≤ T ∧ N.x13.card+q ≤ T ∧
    N.x03.card+z ≤ T ∧ N.x12.card+z ≤ T

def Side (H : Set (Finset α)) (A Y X U V : Finset α) (T b : ℕ) : Prop :=
  ∀ s t : ℕ, s+t=b → ∃ (N : Board α) (q z : ℕ), q+z=2*b ∧ N.Covers A Y ∧
    N.x01=X ∧ N.x23=U ∧ N.x02.card+q ≤ T ∧ N.x13.card+q ≤ T ∧
    N.x03.card+z ≤ T ∧ N.x12.card+z ≤ T ∧ s ≤ q ∧ t ≤ z ∧
    ∀ F ∈ Replies H V, Next H (Live H A Y N) s t F

theorem plain (h : Side H A Y X U V T b) (f : F ∈ Replies H V) : AllSplits H Y b F := by
  intro i j ij W w
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,_,_,next⟩ := h i j ij
  obtain ⟨G,⟨g,last⟩,dis⟩ := next F f W w
  refine ⟨G,⟨g,?_⟩,dis⟩
  intro V v
  obtain ⟨R,⟨e,live⟩,miss⟩ := last V v
  exact ⟨R,⟨e,common live⟩,miss⟩

theorem flexChoice (hp : P7 H) (hr : Resiste H (T+1)) (ha : A ∈ H)
    (board : Flexible A Y X U T b) :
    Side H A Y X U X T b ∨ Side H A Y X U U T b := by
  by_contra no
  obtain ⟨nB,nC⟩ := not_or.mp no
  unfold Side at nB nC
  push Not at nB nC
  obtain ⟨sb,tb,eb,fb⟩ := nB
  obtain ⟨sc,tc,ec,fc⟩ := nC
  have eq : sb+sc+(tb+tc)=2*b := by omega
  obtain ⟨N,cv,b1,b2,c02,c13,c03,c12⟩ := board _ _ eq
  obtain ⟨B,hB,failB⟩ := fb N _ _ eq cv b1 b2 c02 c13 c03 c12 (by omega) (by omega)
  obtain ⟨C,hC,failC⟩ := fc N _ _ eq cv b1 b2 c02 c13 c03 c12 (by omega) (by omega)
  obtain ⟨S,sa,f⟩ := stopLast failB
  obtain ⟨L,la,g⟩ := stopLast failC
  obtain ⟨D,hD,ds,dl⟩ := both hr (X:=N.x02) (by omega) sa la
  obtain ⟨E,hE,es,el⟩ := both hr (X:=N.x13) (by omega) sa la
  obtain ⟨Z0,z0,k0⟩ := stopTriple (f D hD.1 ds)
  obtain ⟨Z1,z1,k1⟩ := stopTriple (f E hE.1 es)
  obtain ⟨Z2,z2,k2⟩ := stopTriple (g D hD.1 dl)
  obtain ⟨Z3,z3,k3⟩ := stopTriple (g E hE.1 el)
  obtain ⟨R,hR,d0,d3⟩ := both hr (X:=N.x03) (by omega) z0 z3
  obtain ⟨Q,hQ,d1,d2⟩ := both hr (X:=N.x12) (by omega) z1 z2
  have wb : B ∈ Replies H N.x01 := b1.symm ▸ hB
  have wc : C ∈ Replies H N.x23 := b2.symm ▸ hC
  rcases stars hp ha cv ⟨B,C,D,E,R,Q⟩ ⟨wb,wc,hD,hE,hR,hQ⟩ with a|a|a|a
  · exact k0 R hR.1 d0 a
  · exact k1 Q hQ.1 d1 a
  · exact k2 Q hQ.1 d2 a
  exact k3 R hR.1 d3 a

#print axioms plain
#print axioms flexChoice
end Escape.Review
