import EscapeOpposite

/-!
The cut can be discarded from the proposed support. Its internal
part costs nothing in the resulting inequality.
Research directed by Fernando Moreno Ruiz.
-/
namespace Escape
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r u T k c : ℕ} {F A Y Z : Finset α}

theorem restore (d : Disjoint F Z) (h : Next H (Common (Y \ Z)) u u F) :
    Next H (Common Y) u u F := by
  intro I i
  obtain ⟨G,⟨g,l⟩,dg⟩ := h I i
  refine ⟨G,⟨g,?_⟩,dg⟩
  intro J j
  obtain ⟨R,⟨o,⟨x,hx⟩⟩,dr⟩ := l J j
  obtain ⟨xr,xn⟩ := mem_sdiff.mp hx
  have xz := disjoint_left.mp d (mem_inter.mp (mem_inter.mp xr).1).1
  exact ⟨R,⟨o,x,mem_sdiff.mpr ⟨xr,fun xy => xn (mem_sdiff.mpr ⟨xy,xz⟩)⟩⟩,dr⟩

/-- All rows missing a common cut must have large contact with the support. -/
theorem contact (hp : P7 H) (hr : Resiste H (T+1)) (ha : A ∈ H)
    (miss : Disjoint A Z)
    (p1 : (A ∩ Y).card+rounding (A ∩ Y).card+2*Z.card+2*u ≤ 2*T)
    (p2 : (A ∩ Y).card+rounding (A ∩ Y).card+6*u ≤ 2*T)
    (cut : ∀ F ∈ H, Disjoint F Z → ¬Next H (Common Y) u u F) :
    6*T < 2*Y.card + (A ∩ Y).card + 2*(Z \ Y).card + 14*u + rounding (A ∩ Y).card := by
  by_contra! no
  have ie : A ∩ (Y \ Z) = A ∩ Y := by
    ext x
    have : x ∈ A → x ∉ Z := fun h => disjoint_left.mp miss h
    simp only [mem_inter,mem_sdiff]
    tauto
  have yi := card_sdiff_add_card_inter Y Z
  have zi := card_sdiff_add_card_inter Z Y
  rw [inter_comm Z Y] at zi
  have stop : ∀ F ∈ H, Disjoint F Z → ¬Next H (Common (Y \ Z)) u u F :=
    fun F f d a => cut F f d (restore d a)
  have noG : ¬Game H (Common (Y \ Z)) Z.card u u := by
    intro g
    obtain ⟨F,⟨f,n⟩,d⟩ := g Z (by omega)
    exact stop F f d n
  obtain ⟨M,cover,fit⟩ := boardFlexible (A:=A ∩ (Y \ Z)) (Y:=Y \ Z) (T:=T-u)
    (r:=Z.card) (s:=u) (t:=u) (congrArg Finset.card ie) inter_subset_right
    (by omega) (by omega) (by omega) (by omega)
  exact adaptive hp hr ha cover fit (by omega) (stop A ha miss) noG

theorem confinement (hp : P7 H) (hr : Resiste H (T+1)) (ha : A ∈ H)
    (ak : A.card=k) (miss : Disjoint A Z)
    (p1 : k+3+2*Z.card+2*u ≤ 2*T) (p2 : k+3+6*u ≤ 2*T)
    (cut : ∀ F ∈ H, Disjoint F Z → ¬Next H (Common Y) u u F) :
    6*T + (A \ Y).card ≤ k+2*Y.card+2*(Z \ Y).card+14*u+2 := by
  have val := card_sdiff_add_card_inter A Y
  have rd : rounding (A ∩ Y).card ≤ 3 := by unfold rounding; split_ifs <;> omega
  have h := contact hp hr ha miss (by omega) (by omega) cut
  omega

theorem unanchored (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (p1 : k+3+2*Z.card+2*u ≤ 2*T) (p2 : k+3+6*u ≤ 2*T)
    (room : k+2*Y.card+2*(Z \ Y).card+14*u+3 ≤ 6*T) :
    ∃ F ∈ H, Disjoint F Z ∧ Next H (Common Y) u u F := by
  by_contra! no
  obtain ⟨F,f,d⟩ := hr Z (by omega)
  have := confinement hp hr f (un F f) d p1 p2 no
  omega

theorem anySupport (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (ny : Y.card ≤ k+T+c)
    (room : 3*k+2*c+2*r+14*u+3 ≤ 4*T) :
    Game H (Common Y) r u u := by
  intro Z z
  have vz : (Z \ Y).card ≤ Z.card := card_le_card sdiff_subset
  obtain ⟨F,f,d,n⟩ := unanchored (Z:=Z) (Y:=Y) (u:=u) hp hr un
    (by omega) (by omega) (by omega)
  exact ⟨F,⟨f,n⟩,d⟩

#print axioms contact
#print axioms confinement
#print axioms anySupport
end Escape
