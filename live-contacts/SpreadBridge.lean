import LiveCuts
import SpreadRows

/-!
Prescribing two positions, a half of the first row and a veto outside it.
The residual conclusion is unconditional in the stated range. It does
not require a positive six-row minimum or the confinement estimate.
Project led by Fernando Moreno Ruiz.
-/
namespace SpreadBridge
open Finset Cobertura CrossTraces FocusBridge

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D F G J L : Finset α} {K : Frame α} {k T p : ℕ}

/-- An integral lower bound on the residual number, prior to removing
dead points. -/
def reserve (k T : ℕ) := (4*T-3*k)/2

/-- All conclusions refer to the same four rows and live set. -/
def Joint (H : Set (Finset α)) (K : Frame α) (k T : ℕ) : Prop :=
  K.In H ∧ EmptyTriple K ∧ 2*T < (base K).card ∧
  T-(k+1)/2 ≤ (K.d \ base K).card ∧
  3*T < (base K ∪ K.d).card + (k+1)/2 ∧
  (∀ Z, Blocks K Z → ∃ p, Certificate H K Z T p) ∧
  let Z := cut K K.d
  let Y := side K K.d
  let m := reserve k T + (dead K).card
  Z.card + m ≤ T ∧
  (∃ p, Certificate H K K.d T p ∧ m < p) ∧
  (proj H K K.d).Nonempty ∧
  (∀ F ∈ H, Disjoint F Z → 2*m+1 ≤ (F ∩ Y).card) ∧
  (∀ F ∈ H, Disjoint F Z → ∀ G ∈ H, Disjoint G Z →
    m+1 ≤ (F ∩ G ∩ Y).card ∧ Hits H (Z ∪ (F ∩ G ∩ Y))) ∧
  3*m+1 ≤ Y.card

/-- Arbitrary prescribed first half and common veto. -/
theorem prescribed (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (a : A∈H) (d : D∈H)
    (la : L ⊆ A) (cl : L.card=(k+1)/2) (jd : J ⊆ D \ A)
    (cj : J.card=T-(k+1)/2) :
    ∃ K : Frame α, K.a = A ∧ K.d = D ∧
      Disjoint K.b L ∧ Disjoint K.c (A \ L) ∧ J ⊆ D \ base K ∧ Joint H K k T := by
  obtain ⟨B,b,C,c,bl,cr,jx,core,big,dist,small,wide⟩ :=
    SpreadRows.prescribed hp hr un margin a d la cl jd cj
  let K : Frame α := ⟨A,B,C,D⟩
  have rows : K.In H := ⟨a,b,c,d⟩
  have et : EmptyTriple K := core
  have all : ∀ Z, Blocks K Z → ∃ p, Certificate H K Z T p :=
    fun _ block => certificate hp hr rows et block
  obtain ⟨p,hp'⟩ := all K.d (fourth K)
  have pay := accounting K
  rw [inter_comm D] at small
  change (base K ∩ K.d).card + reserve k T ≤ T at small
  have cost : (cut K K.d).card + (reserve k T + (dead K).card) ≤ T := by omega
  have low := hp'.2.2.2.1
  have high : reserve k T + (dead K).card < p := by omega
  exact ⟨K,rfl,rfl,bl,cr,jx,rows,et,big,dist,wide,all,cost,⟨p,hp',high⟩,residual hp' high⟩

/-- For any eligible pair the same prescribed half can be used. -/
theorem provided (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (a : A∈H) (d : D∈H)
    (dist : T-(k+1)/2 ≤ (D \ A).card) :
    ∃ K : Frame α, K.a = A ∧ K.d = D ∧ Joint H K k T := by
  obtain ⟨J,jd,cj⟩ := exists_subset_card_eq dist
  obtain ⟨L,la,cl⟩ := exists_subset_card_eq (s := A) (n := (k+1)/2)
    (by rw [un A a]; omega)
  obtain ⟨K,ka,kd,_,_,_,out⟩ := prescribed hp hr un margin a d la cl jd cj
  exact ⟨K,ka,kd,out⟩

theorem every (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (a : A∈H) :
    ∃ K : Frame α, K.a = A ∧ (A ∩ K.d).card+T ≤ k ∧ Joint H K k T := by
  obtain ⟨D,d,far⟩ := Spreading.distant hr un tk a
  have n := card_sdiff_add_card_inter D A
  rw [un D d,inter_comm D A] at n
  obtain ⟨K,ka,kd,out⟩ := provided hp hr un margin a d (by omega)
  exact ⟨K,ka,by rw [kd]; exact far,out⟩

#print axioms prescribed
#print axioms provided
#print axioms every
end SpreadBridge
