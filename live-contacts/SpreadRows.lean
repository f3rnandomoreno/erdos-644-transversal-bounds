import Spreading

/-!
Prescribe the first and fourth rows and retain a common veto on the
other two. This isolates the exact amount of transversal budget left
after the live points of the fourth row have been excluded.
Fernando Moreno Ruiz, project lead.
-/

namespace SpreadRows
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D J L : Finset α} {k T : ℕ}

/-- The common veto and the first half can both be fixed in advance. -/
theorem prescribed (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (a : A∈H) (d : D∈H)
    (la : L ⊆ A) (cl : L.card=(k+1)/2) (jd : J ⊆ D \ A)
    (cj : J.card=T-(k+1)/2) :
    ∃ B ∈ H, ∃ C ∈ H, Disjoint B L ∧ Disjoint C (A \ L) ∧
      J ⊆ D \ (A ∪ B ∪ C) ∧ A ∩ B ∩ C = ∅ ∧ 2*T < (A ∪ B ∪ C).card ∧
      T-(k+1)/2 ≤ (D \ (A ∪ B ∪ C)).card ∧
      (D ∩ (A ∪ B ∪ C)).card + (4*T-3*k)/2 ≤ T ∧
      3*T < (A ∪ B ∪ C ∪ D).card+(k+1)/2 := by
  obtain ⟨B,b,C,c,bl,cr,bj,cj',wide⟩ :=
    Spreading.spread hp hr un margin a la cl (X := J) (by omega)
  have cut : J ⊆ D \ (A ∪ B ∪ C) := by
    intro x hx
    obtain ⟨xd,na⟩ := mem_sdiff.mp (jd hx)
    have nb := disjoint_left.mp bj.symm hx
    have nc := disjoint_left.mp cj'.symm hx
    exact mem_sdiff.mpr ⟨xd,by simp [na,nb,nc]⟩
  have tri : A ∩ B ∩ C = ∅ := by
    refine disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr ?_)
    intro x xab xc
    obtain ⟨xa,xb⟩ := mem_inter.mp xab
    exact disjoint_left.mp cr xc (mem_sdiff.mpr ⟨xa,disjoint_left.mp bl xb⟩)
  have big := card_le_card cut
  have kd := un D d
  have split := card_sdiff_add_card_inter D (A ∪ B ∪ C)
  have ext := card_sdiff_add_card D (A ∪ B ∪ C)
  rw [union_comm D] at ext
  exact ⟨B,b,C,c,bl,cr,cut,tri,wide,by omega,by omega,by omega⟩

/-- Only the stated lower bound on D outside A is required. -/
theorem provided (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (_tk : T ≤ k) (a : A∈H) (d : D∈H)
    (dist : T-(k+1)/2 ≤ (D \ A).card) :
    ∃ B ∈ H, ∃ C ∈ H, A ∩ B ∩ C = ∅ ∧ 2*T < (A ∪ B ∪ C).card ∧
      T-(k+1)/2 ≤ (D \ (A ∪ B ∪ C)).card ∧
      (D ∩ (A ∪ B ∪ C)).card + (4*T-3*k)/2 ≤ T ∧
      3*T < (A ∪ B ∪ C ∪ D).card+(k+1)/2 := by
  obtain ⟨J,jd,cj⟩ := exists_subset_card_eq dist
  obtain ⟨L,la,cl⟩ := exists_subset_card_eq (s := A) (n := (k+1)/2)
    (by rw [un A a]; omega)
  obtain ⟨B,b,C,c,_,_,_,rest⟩ := prescribed hp hr un margin a d la cl jd cj
  exact ⟨B,b,C,c,rest⟩

#print axioms prescribed
#print axioms provided
end SpreadRows
