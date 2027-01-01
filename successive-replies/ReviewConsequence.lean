import ReviewAnchored
import EscapeClusters

/- Row-dependent cuts. A single bound on the sum suffices, even if the
entire cost is sometimes on the second and sometimes on the third move.
The second criterion specializes EscapeClusters.localBound.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Review
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r b k c T : ℕ} {F A Y Z : Finset α}

theorem rowwiseBound (hp : P7 H) (hr : Resiste H (T+1)) (tk : T ≤ k)
    (ha : A ∈ H) (ak : A.card=k) (ay : A ⊆ Y) (ny : Y.card ≤ k+T+c)
    (cuts : ∀ F ∈ H, Disjoint F Z → ∃ s t : ℕ, s+t ≤ b ∧ ¬Next H (Common Y) s t F) :
    4*T < 3*k+2*c+2*Z.card+4*b+rounding k := by
  by_contra! fit
  obtain ⟨F,⟨hf,good⟩,dis⟩ := (anchoredAll hp hr tk ha ak ay ny fit).2 Z (by omega)
  obtain ⟨s,t,st,no⟩ := cuts F hf dis
  apply no
  intro W w
  obtain ⟨G,⟨g,l⟩,d⟩ := good s (b-s) (by omega) W w
  exact ⟨G,⟨g,fun V v => l V (by omega)⟩,d⟩

theorem rowwiseLocal (hp : P7 H) (hr : Resiste H (T+1)) (tk : T ≤ k)
    (ha : A ∈ H) (ak : A.card=k) (ay : A ⊆ Y) (ny : Y.card ≤ k+T+c)
    (cuts : ∀ F ∈ H, Disjoint F Z → ∃ U : Finset α, U.card ≤ b ∧
      ∀ G ∈ H, Disjoint G U → U.card + ((F ∩ G) \ Y).card ≤ b) :
    4*T < 3*k+2*c+2*Z.card+4*b+rounding k := by
  apply rowwiseBound hp hr tk ha ak ay ny
  intro F f d
  obtain ⟨U,u,p⟩ := cuts F f d
  refine ⟨U.card,b-U.card,by omega,?_⟩
  intro next
  obtain ⟨G,⟨g,l⟩,e⟩ := next U (by omega)
  have := p G g e
  have := Escape.shared l
  omega

#print axioms rowwiseBound
#print axioms rowwiseLocal
end Escape.Review
