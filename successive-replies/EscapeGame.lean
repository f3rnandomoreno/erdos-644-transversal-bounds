import Pressure

/-!
Nested resistance and a six-query selection argument.
Research directed by Fernando Moreno Ruiz.
-/
namespace Escape
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r s t T : ℕ} {F G X U V : Finset α}
abbrev Relation (α : Type*) := Finset α → Finset α → Finset α → Prop
variable {P : Relation α}

def Replies (H : Set (Finset α)) (X : Finset α) :=
  {F | F ∈ H ∧ Disjoint F X}

def Last (H : Set (Finset α)) (P : Relation α) (t : ℕ) (F G : Finset α) :=
  Resiste {R | R ∈ H ∧ P F G R} (t+1)

def Next (H : Set (Finset α)) (P : Relation α) (s t : ℕ) (F : Finset α) :=
  Resiste {G | G ∈ H ∧ Last H P t F G} (s+1)

def Game (H : Set (Finset α)) (P : Relation α) (r s t : ℕ) :=
  Resiste {F | F ∈ H ∧ Next H P s t F} (r+1)

omit [DecidableEq α] in
theorem failed (no : ¬ Resiste H (s+1)) :
    ∃ U : Finset α, U.card ≤ s ∧ ∀ F ∈ H, ¬ Disjoint F U := by
  unfold Resiste at no
  push Not at no
  obtain ⟨U,hu,h⟩ := no
  exact ⟨U,by omega,h⟩

theorem twoExtra (hr : Resiste H (T+1)) (room : X.card + 2*s ≤ T)
    (u : U.card ≤ s) (v : V.card ≤ s) :
    ∃ F ∈ Replies H X, Disjoint F U ∧ Disjoint F V := by
  obtain ⟨F,hF,d⟩ := hr (X ∪ U ∪ V) (by have := tresCard X U V; omega)
  rw [disjoint_union_right,disjoint_union_right] at d
  exact ⟨F,⟨hF,d.1.1⟩,d.1.2,d.2⟩

omit [DecidableEq α] in
theorem stopLast (no : ¬ Next H P s t F) :
    ∃ U : Finset α, U.card ≤ s ∧ ∀ G ∈ H, Disjoint G U → ¬ Last H P t F G := by
  obtain ⟨U,u,f⟩ := failed no
  exact ⟨U,u,fun G g d a => f G ⟨g,a⟩ d⟩

omit [DecidableEq α] in
theorem stopTriple (no : ¬ Last H P t F G) :
    ∃ U : Finset α, U.card ≤ t ∧ ∀ R ∈ H, Disjoint R U → ¬ P F G R := by
  obtain ⟨U,u,f⟩ := failed no
  exact ⟨U,u,fun R e d a => f R ⟨e,a⟩ d⟩

variable {X01 X23 X02 X13 X03 X12 : Finset α}

/-- The first orientation is chosen before any of the three extra vetoes. -/
theorem orientation (hr : Resiste H (T+1))
    (c02 : X02.card + 2*s ≤ T) (c13 : X13.card + 2*s ≤ T)
    (c03 : X03.card + 2*t ≤ T) (c12 : X12.card + 2*t ≤ T)
    (win : ∀ B ∈ Replies H X01, ∀ C ∈ Replies H X23, ∀ D ∈ Replies H X02,
      ∀ E ∈ Replies H X13, ∀ R ∈ Replies H X03, ∀ S ∈ Replies H X12,
        P B D R ∨ P B E S ∨ P C D S ∨ P C E R) :
    (∀ B ∈ Replies H X01, Next H P s t B) ∨
    (∀ C ∈ Replies H X23, Next H P s t C) := by
  by_contra no
  push Not at no
  obtain ⟨⟨B,hB,nB⟩,⟨C,hC,nC⟩⟩ := no
  obtain ⟨U,u,f⟩ := stopLast nB
  obtain ⟨V,v,g⟩ := stopLast nC
  obtain ⟨D,hD,dU,dV⟩ := twoExtra hr c02 u v
  obtain ⟨E,hE,eU,eV⟩ := twoExtra hr c13 u v
  obtain ⟨Z0,z0,k0⟩ := stopTriple (f D hD.1 dU)
  obtain ⟨Z1,z1,k1⟩ := stopTriple (f E hE.1 eU)
  obtain ⟨Z2,z2,k2⟩ := stopTriple (g D hD.1 dV)
  obtain ⟨Z3,z3,k3⟩ := stopTriple (g E hE.1 eV)
  obtain ⟨R,hR,d0,d3⟩ := twoExtra hr c03 z0 z3
  obtain ⟨S,hS,d1,d2⟩ := twoExtra hr c12 z1 z2
  rcases win B hB C hC D hD E hE R hR S hS with a|a|a|a
  · exact k0 R hR.1 d0 a
  · exact k1 S hS.1 d1 a
  · exact k2 S hS.1 d2 a
  exact k3 R hR.1 d3 a

theorem ofOrientation (hr : Resiste H (T+1)) (room : X.card+r ≤ T)
    (ok : ∀ F ∈ Replies H X, Next H P s t F) : Game H P r s t := by
  intro Z z
  obtain ⟨F,hF,d⟩ := hr (X ∪ Z) (by have := card_union_le X Z; omega)
  obtain ⟨dx,dz⟩ := disjoint_union_right.mp d
  exact ⟨F,⟨hF,ok F ⟨hF,dx⟩⟩,dz⟩

omit [DecidableEq α] in
theorem mono {Q : Relation α}
    (game : Game H P r s t) (h : ∀ F G R, P F G R → Q F G R) :
    Game H Q r s t := by
  intro X x
  obtain ⟨F,⟨f,n⟩,d⟩ := game X x
  refine ⟨F,⟨f,?_⟩,d⟩
  intro Y y
  obtain ⟨G,⟨g,l⟩,e⟩ := n Y y
  refine ⟨G,⟨g,?_⟩,e⟩
  intro Z z
  obtain ⟨R,⟨o,p⟩,u⟩ := l Z z
  exact ⟨R,⟨o,h F G R p⟩,u⟩

theorem split (E : Finset α) (h : E.card ≤ r+s) :
    ∃ U V : Finset α, E ⊆ U ∪ V ∧ U.card ≤ r ∧ V.card ≤ s := by
  obtain ⟨U,ue,cu⟩ := exists_subset_card_eq (s:=E) (n:=min r E.card) (min_le_right _ _)
  refine ⟨U,E \ U,?_,by omega,?_⟩
  · rw [union_sdiff_of_subset ue]
  rw [card_sdiff_of_subset ue]
  omega

theorem support {W : Finset α} (game : Game H P r s t)
    (loc : ∀ F G R, P F G R → ((F ∩ G ∩ R) ∩ W).Nonempty) :
    r+s+t < W.card := by
  by_contra! no
  obtain ⟨L,Z,cov,a,b⟩ := split (r:=r+s) (s:=t) W no
  obtain ⟨I,J,lr,i,j⟩ := split (r:=r) (s:=s) L a
  obtain ⟨F,⟨_,n⟩,di⟩ := game I (by omega)
  obtain ⟨G,⟨_,l⟩,dj⟩ := n J (by omega)
  obtain ⟨R,⟨_,p⟩,dz⟩ := l Z (by omega)
  obtain ⟨x,hx⟩ := loc F G R p
  simp only [mem_inter] at hx
  rcases mem_union.mp (cov hx.2) with h|h
  · rcases mem_union.mp (lr h) with e|e
    · exact disjoint_left.mp di hx.1.1.1 e
    exact disjoint_left.mp dj hx.1.1.2 e
  exact disjoint_left.mp dz hx.1.2 h

#print axioms orientation
#print axioms support
end Escape
