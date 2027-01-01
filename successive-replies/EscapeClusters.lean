import EscapeProfile

/-!
A sufficient obstruction to a nested game. The small second cover
may vary with the first row. No individual width bound is imposed.
Research directed by Fernando Moreno Ruiz.
-/
namespace Escape
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r s t k T c : ℕ} {Y Z A F G : Finset α}

theorem shared (h : Last H (Common Y) t F G) :
    t < ((F ∩ G) \ Y).card := by
  by_contra! no
  obtain ⟨R,⟨_,⟨x,hx⟩⟩,d⟩ := h ((F ∩ G) \ Y) (by omega)
  obtain ⟨xr,xy⟩ := mem_sdiff.mp hx
  exact disjoint_left.mp d (mem_inter.mp xr).2 (mem_sdiff.mpr ⟨(mem_inter.mp xr).1,xy⟩)

theorem width (h : Next H (Common Y) s t F) :
    s+t < (F \ Y).card := by
  by_contra! no
  obtain ⟨U,V,cov,hu,hv⟩ := split (F \ Y) (r:=s) (s:=t) no
  obtain ⟨G,⟨_,l⟩,d⟩ := h U (by omega)
  have sub : (F ∩ G) \ Y ⊆ V := by
    intro x hx
    obtain ⟨h,n⟩ := mem_sdiff.mp hx
    obtain ⟨f,g⟩ := mem_inter.mp h
    exact (mem_union.mp (cov (mem_sdiff.mpr ⟨f,n⟩))).resolve_left (disjoint_left.mp d g)
  exact (not_lt_of_ge ((card_le_card sub).trans hv)) (shared l)

def Local (H : Set (Finset α)) (Y Z : Finset α) (s t : ℕ) :=
  ∀ F ∈ H, Disjoint F Z → ∃ U : Finset α, U.card ≤ s ∧
    ∀ G ∈ H, Disjoint G U → ((F ∩ G) \ Y).card ≤ t

theorem noGame (cost : Z.card ≤ r) (sparse : Local H Y Z s t) :
    ¬Game H (Common Y) r s t := by
  intro game
  obtain ⟨F,⟨f,n⟩,d⟩ := game Z (by omega)
  obtain ⟨U,u,p⟩ := sparse F f d
  obtain ⟨G,⟨g,l⟩,e⟩ := n U (by omega)
  exact (not_lt_of_ge (p G g e)) (shared l)

theorem localBound (hp : P7 H) (hr : Resiste H (T+1)) (tk : T ≤ k)
    (ha : A ∈ H) (ak : A.card=k) (ay : A ⊆ Y) (cy : Y.card ≤ k+T+c)
    (sparse : Local H Y Z s t) :
    4*T < 3*k+2*c+2*Z.card+4*s+4*t+rounding k :=
  criterion hp hr tk ha ak ay cy (noGame le_rfl sparse)

theorem clusterBound {β : Type*} (hp : P7 H) (hr : Resiste H (T+1)) (tk : T ≤ k)
    (ha : A ∈ H) (ak : A.card=k) (ay : A ⊆ Y) (cy : Y.card ≤ k+T+c)
    (id' : Finset α → β)
    (bus : ∀ i, ∃ V : Finset α, V.card ≤ s ∧ ∀ G ∈ H, id' G = i → ¬ Disjoint G V)
    (across : ∀ F ∈ H, ∀ G ∈ H, id' F ≠ id' G → ((F ∩ G) \ Y).card ≤ t) :
    4*T < 3*k+2*c+4*s+4*t+rounding k := by
  have sparse : Local H Y ∅ s t := by
    intro F f _
    obtain ⟨V,v,cov⟩ := bus (id' F)
    exact ⟨V,v,fun G g d => across F f G g (fun h => cov G g h.symm d)⟩
  have b := localBound hp hr tk ha ak ay cy sparse
  simpa using b

#print axioms width
#print axioms localBound
#print axioms clusterBound
end Escape
