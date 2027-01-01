import EscapeDesign

/-!
For every positive m the abstract data have a realization. This version
uses private exterior points. Its six exceptional rows inherit the
twenty-block design of the earlier four-anchor construction.
Research directed by Fernando Moreno Ruiz.
-/
namespace Escape
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ}

theorem Palette.finite (P : Palette α m) : P.H.Finite := by
  let L := P.U.powerset.image fun S => S ∪ P.petal S
  apply L.finite_toSet.subset
  rintro _ ⟨S,h,rfl⟩
  exact mem_image.mpr ⟨S,mem_powerset.mpr (P.basic h).1,rfl⟩

namespace Design

theorem bounds {S : Finset (World m)} (h : Valid m (core m) (ref m) S) :
    S ⊆ core m ∧ 100*m ≤ S.card ∧ S.card ≤ 108*m := by
  rcases h with ⟨su,cs,_⟩|⟨i,rfl⟩
  · exact ⟨su,by omega,by omega⟩
  exact ⟨inc m i,by rw [half],by rw [half]; omega⟩

def make (pos : 0 < m) : Palette (World m) m where
  pos := pos
  U := core m
  A := ref m
  petal := add
  size := coreSize m
  incl := inc m
  half := half m
  dist := far m
  degree := low
  dis := fun S _ => outside S
  total := by
    intro S h
    have := (bounds h).2.2
    rw [add,card_map,card_range]
    omega
  six := by
    intro i j ne
    apply pair (inc m i) (inc m j)
    intro e
    have d := far m i j ne
    rw [e,union_idempotent,half] at d
    omega
  swap := by
    intro R ru _ i hi j hj ne
    obtain ⟨iu,ir⟩ := mem_sdiff.mp hi
    apply pair (insert_subset iu ru) (insert_subset (mem_sdiff.mp hj).1 ru)
    intro eq
    have ij : i ∈ insert j R := by rw [← eq]; simp
    exact ne ((mem_insert.mp ij).resolve_right ir)
  tags := by
    intro S h
    obtain ⟨su,lo,_⟩ := bounds h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<S.card by omega)
    refine ⟨{x},by simp,?_⟩
    intro V v nd
    have e : S=V := by
      by_contra n
      exact nd (pair su (bounds v).1 n)
    subst V
    exact not_disjoint_iff.mpr ⟨x,hx,mem_singleton_self x⟩

theorem exampleFamily (pos : 0 < m) :
    ∃ H : Set (Finset (World m)), H.Finite ∧
      (∀ F ∈ H, F.card=120*m) ∧ (∀ F ∈ H, ∀ G ∈ H, (F ∩ G).Nonempty) ∧
      Resiste H (92*m+1) ∧
      (∃ Z : Finset (World m), Z.card=92*m+1 ∧ ∀ F ∈ H, ¬Disjoint F Z) ∧
      (∀ F ∈ H, ∃ Z : Finset (World m), Z.card=92*m ∧ Disjoint F Z ∧
        ∀ G ∈ H, Disjoint G Z → G=F) ∧
      (∃ R : Lista (World m), Minima H R ∧ (quad R).card=0) ∧
      (∀ Z Y : Finset (World m), Z.card ≤ 28*m → Y.card ≤ 250*m →
        ∃ F ∈ H, Disjoint F Z ∧ 12*m ≤ (F \ Y).card+3) ∧
      ∃ F ∈ H, ∃ Y : Finset (World m), F ⊆ Y ∧ Y.card=212*m ∧
        Resiste {G | G ∈ H ∧ 5*m < (G \ Y).card} (92*m-32+1) ∧
        ¬Game H (Common Y) 0 2 0 ∧ ¬P7 H := by
  let P := make pos
  exact ⟨P.H,P.finite,P.uniform,P.intersecting,P.resistant,P.upper,P.critical,
    ⟨P.special,P.minimum⟩,fun _ _ c n => P.large c n,P.separation⟩

#print axioms Palette.finite
#print axioms make
#print axioms exampleFamily
end Design
end Escape
