import PairPayment
import SplitVetos

/-!
For any prescribed distant pair, one veto inside a single row
forces the intersections of all reply pairs to pay on that fixed pair.
No assumption about the six-row minimum is made.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBranch
open Finset Cobertura CrossTraces PairPayment SplitVetos
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B D F G J Z : Finset α} {k T r : ℕ}

/-- The first branch counts only endpoints having a partner. -/
def PartnerCost (H : Set (Finset α)) (A B Z : Finset α) (k T : ℕ) : Prop :=
  ∀ F ∈ Replies H Z, ∀ G ∈ Replies H Z,
    Hits H (Z ∪ paid A B Z F G) ∧
    2*T + ((A ∩ B) ∩ paid A B Z F G).card < k + (A ∩ B).card + 2*(paid A B Z F G).card

/-- In the other branch we retain the actual triple estimate. When it
is positive the union of the veto and the pair trace hits all of H. -/
def DenseCost (H : Set (Finset α)) (A B Z : Finset α) (k T r : ℕ) : Prop :=
  ∀ F ∈ Replies H Z, ∀ G ∈ Replies H Z,
    3*T+(A ∩ B).card+2 ≤ 2*k+3*r+(share A B F G).card ∧
    (∀ J ∈ Replies H Z,
      5*T+2*(A ∩ B).card+3 ≤ 4*k+5*r+(J ∩ share A B F G).card) ∧
    (4*k+5*r ≤ 5*T+2*(A ∩ B).card+2 → Hits H (Z ∪ share A B F G))

/-- The same numerical condition on the exterior is used for every
member avoiding the original overlap. -/
def Dense (H : Set (Finset α)) (A B : Finset α) (T r : ℕ) : Prop :=
  ∀ D ∈ H, Disjoint D (A ∩ B) → T < (D ∩ (A ∪ B)).card + r

theorem dense_cost (ka : A.card=k) (kb : B.card=k) (core : Dense H A B T r)
    (pz : A ∩ B ⊆ Z) (zu : Z ⊆ A ∪ B) (cz : Z.card+r=T) :
    DenseCost H A B Z k T r := by
  let X := (A ∪ B) \ Z
  have ux : X.card + Z.card = (A ∪ B).card := card_sdiff_add_card_eq_card zu
  have un := card_union_add_card_inter A B
  have cl (W : Finset α) (hw : W ∈ Replies H Z) :
      W ∩ (A ∪ B) ⊆ X ∧ T < (W ∩ (A ∪ B)).card + r := by
    refine ⟨?_,core W hw.1 (hw.2.mono_right pz)⟩
    intro x h
    obtain ⟨xw,hx⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨hx,disjoint_left.mp hw.2 xw⟩
  intro F f G g
  obtain ⟨fx,cf⟩ := cl F f
  obtain ⟨gx,cg⟩ := cl G g
  have split := card_union_add_card_inter (F ∩ (A ∪ B)) (G ∩ (A ∪ B))
  have same : (F ∩ (A ∪ B)) ∩ (G ∩ (A ∪ B)) = share A B F G := by
    ext x
    simp only [share,mem_inter]
    grind
  rw [same] at split
  have small := card_le_card (union_subset fx gx)
  have ex : share A B F G ⊆ X := by
    rw [← same]
    exact inter_subset_left.trans fx
  have size : 3*T+(A ∩ B).card+2 ≤ 2*k+3*r+(share A B F G).card := by omega
  have three (J : Finset α) (j : J ∈ Replies H Z) :
      5*T+2*(A ∩ B).card+3 ≤ 4*k+5*r+(J ∩ share A B F G).card := by
    obtain ⟨jx,cj⟩ := cl J j
    have cap := card_le_card (union_subset jx ex)
    have sum := card_union_add_card_inter (J ∩ (A ∪ B)) (share A B F G)
    have eq : J ∩ (A ∪ B) ∩ share A B F G = J ∩ share A B F G := by
      ext x
      simp only [share,mem_inter]
      grind
    rw [eq] at sum
    omega
  refine ⟨size,three,?_⟩
  intro positive J j
  by_cases dis : Disjoint J Z
  · have := three J ⟨j,dis⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (J ∩ share A B F G).card by omega)
    exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_union_right _ (mem_inter.mp hx).2⟩⟩
  obtain ⟨x,xj,xz⟩ := not_disjoint_iff.mp dis
  exact ⟨x,mem_inter.mpr ⟨xj,mem_union_left _ xz⟩⟩

/-- In either branch all extensions of a single prescribed set inside
one row are allowed. The branches themselves do not depend on that extension. -/
theorem alternatives (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (a : A∈H) (b : B∈H) (fit : k+(A ∩ B).card+r ≤ 2*T) :
    (∃ D ∈ H, A ∩ B ∩ D = ∅ ∧ (D ∩ (A ∪ B)).card+r ≤ T ∧
      ∀ Z, D ∩ (A ∪ B) ⊆ Z → Z ⊆ D → Z.card+r=T → PartnerCost H A B Z k T) ∨
    (Dense H A B T r ∧
      ∀ Z, A ∩ B ⊆ Z → Z ⊆ A ∪ B → Z.card+r=T → DenseCost H A B Z k T r) := by
  by_cases core : Dense H A B T r
  · exact .inr ⟨core,fun _ pz zu cz => dense_cost (un _ a) (un _ b) core pz zu cz⟩
  unfold Dense at core
  push Not at core
  obtain ⟨D,d,dis,sz⟩ := core
  have abd := disjoint_iff_inter_eq_empty.mp dis.symm
  have kd := un D d
  refine .inl ⟨D,d,abd,sz,?_⟩
  intro Z block zd cz F f G g
  have ans := pair hp hr a b d f.1 g.1 abd zd block f.2 g.2 (by omega) (by omega)
  rwa [kd] at ans

/-- Numerical and transversal conclusions shared by the branches. -/
def Uniform (H : Set (Finset α)) (A B Z : Finset α) (k T r : ℕ) : Prop :=
  Resiste (Replies H Z) (r+1) ∧
  ∀ F ∈ Replies H Z, ∀ G ∈ Replies H Z,
    3*T < 2*k+2*(share A B F G).card ∧
    (4*k+5*r ≤ 5*T+2*(A ∩ B).card+2 → Hits H (Z ∪ share A B F G))

theorem common (hr : Resiste H (T+1)) (far : (A ∩ B).card+T ≤ k)
    (budget : 2*k+6*r ≤ 3*T) (cz : Z.card+r=T)
    (cases : PartnerCost H A B Z k T ∨ DenseCost H A B Z k T r) :
    Uniform H A B Z k T r := by
  refine ⟨inherit_resistance hr cz.le,?_⟩
  intro F f G g
  rcases cases with first | second
  · obtain ⟨hit,val⟩ := first F f G g
    have low := card_le_card (sub A B Z F G)
    refine ⟨by omega,?_⟩
    intro _ J j
    obtain ⟨x,hx⟩ := hit J j
    exact ⟨x,inter_subset_inter (Subset.refl _) (union_subset_union
      (Subset.refl _) (sub A B Z F G)) hx⟩
  obtain ⟨val,_,hit⟩ := second F f G g
  exact ⟨by omega,hit⟩


/-- The selected veto fits in a row even in the dense branch. -/
theorem witness (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (a : A∈H) (b : B∈H) (fit : k+(A ∩ B).card+r ≤ 2*T) :
    ∃ D ∈ H, ∃ Z ⊆ D, Z.card+r=T ∧
      (PartnerCost H A B Z k T ∨ DenseCost H A B Z k T r) := by
  rcases alternatives hp hr un tk a b fit with first|second
  · obtain ⟨D,d,_,sz,cost⟩ := first
    obtain ⟨Z,block,zd,cz⟩ := exists_subsuperset_card_eq
      (n := T-r) (show D ∩ (A ∪ B) ⊆ D from inter_subset_left) (by omega)
      (by rw [un D d]; omega)
    have eq : Z.card+r=T := by omega
    exact ⟨D,d,Z,zd,eq,.inl (cost Z block zd eq)⟩
  obtain ⟨Z,pz,za,cz⟩ := exists_subsuperset_card_eq
    (n := T-r) (show A ∩ B ⊆ A from inter_subset_left) (by omega)
    (by rw [un A a]; omega)
  have eq : Z.card+r=T := by omega
  exact ⟨A,a,Z,za,eq,.inr (second.2 Z pz (za.trans subset_union_left) eq)⟩

/-- Keeping the actual overlap allows a larger reserve or a stronger
projected intersection. No requirement that this be a distant pair. -/
theorem at_overlap (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (a : A∈H) (b : B∈H) (fit : k+(A ∩ B).card+r ≤ 2*T)
    (budget : 3*k+6*r ≤ 4*T+3*(A ∩ B).card+3) :
    ∃ D ∈ H, ∃ Z ⊆ D, Z.card+r=T ∧ Resiste (Replies H Z) (r+1) ∧
      ∀ F ∈ Replies H Z, ∀ G ∈ Replies H Z,
        2*T < k+(A ∩ B).card+2*(share A B F G).card ∧
        (4*k+5*r ≤ 5*T+2*(A ∩ B).card+2 → Hits H (Z ∪ share A B F G)) := by
  obtain ⟨D,d,Z,zd,cz,choice⟩ := witness hp hr un tk a b fit
  refine ⟨D,d,Z,zd,cz,inherit_resistance hr cz.le,?_⟩
  intro F f G g
  rcases choice with first|second
  · obtain ⟨hit,val⟩ := first F f G g
    have low := card_le_card (sub A B Z F G)
    refine ⟨by omega,?_⟩
    intro _ J j
    obtain ⟨x,hx⟩ := hit J j
    exact ⟨x,inter_subset_inter (Subset.refl _) (union_subset_union
      (Subset.refl _) (sub A B Z F G)) hx⟩
  obtain ⟨val,_,hit⟩ := second F f G g
  exact ⟨by omega,hit⟩

/-- The same fixed pair A,B is the support of the conclusion for all
replies. Each of the two branches gives a veto inside one actual row. -/
theorem uniform (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (a : A∈H) (b : B∈H) (far : (A ∩ B).card+T ≤ k)
    (budget : 2*k+6*r ≤ 3*T) :
    ∃ D ∈ H, ∃ Z ⊆ D, Z.card+r=T ∧ Uniform H A B Z k T r := by
  obtain ⟨D,d,Z,zd,cz,choice⟩ := witness hp hr un tk a b (r := r) (by omega)
  exact ⟨D,d,Z,zd,cz,common hr far budget cz choice⟩

#print axioms dense_cost
#print axioms alternatives
#print axioms common
#print axioms witness
#print axioms at_overlap
#print axioms uniform
end PairBranch
