import Moves

/-!
The second reply can omit additional vertices in three parts of the
blocking partition. Each possible location makes one of the three
remaining choices of order affordable.
Research directed by Fernando Moreno Ruiz.
-/
namespace FlexBudget
open Finset
variable {α : Type*} [DecidableEq α]

set_option maxHeartbeats 600000 in
private theorem choose {p q i w v x y m n : ℕ} (pw : p ≤ w) (qw : q ≤ w)
    (ip : i ≤ p) (vw : v ≤ w) (holes : q ≤ x+y+m+n) :
    ∃ a b e₁ e₃ h l : ℕ, a≤x ∧ b≤y ∧ e₁≤m ∧ e₃≤n ∧
    a≤p ∧ b≤w ∧ e₁+e₃≤w-v ∧
    p+b ≤ w+a+h ∧ q+b ≤ w+a+l ∧ p+q+b ≤ i+w+a+h+l ∧
    i+a ≤ p+b+e₃ ∧ h+v+e₁+e₃ ≤ w+a+b ∧ l ≤ v+e₁ ∧
    (w+h+l+e₃ ≤ w+a+b ∨
     w+i+l+a ≤ p+b+e₃+v+e₁ ∨
     w+i+h+v+e₁ ≤ p+2*b+w) := by
  by_cases u : v+i ≤ p+y
  · let b := v+i-p
    refine ⟨0,b,0,0,p+2*b-(i+v),v,?_⟩
    unfold b
    omega
  by_cases z : w+i ≤ v+p+m+n
  · let e := w+i-(v+p)
    let e₁ := min e m
    refine ⟨0,0,e₁,e-e₁,w-v-e,p+v+e-(w+i),?_⟩
    unfold e₁ e
    omega
  let a := (p+q+1-(i+w))/2
  refine ⟨a,0,0,0,0,a,?_⟩
  unfold a
  omega

set_option maxHeartbeats 600000 in
theorem fit {P Q : Finset α} {w v x y m n : ℕ} (pw : P.card ≤ w) (qw : Q.card ≤ w)
    (vw : v ≤ w) (holes : Q.card ≤ x+y+m+n) :
    ∃ a b e₁ e₃ : ℕ, a≤x ∧ b≤y ∧ e₁≤m ∧ e₃≤n ∧
      ∃ c03 c12 c13 c23 : ℕ, c03+a≤P.card+b+e₃ ∧ c12+b≤w+a ∧
        c13+v+e₁+e₃≤w+a+b ∧ c23≤v+e₁ ∧
        Moves.Route P Q w c03 c12 c13 c23 := by
  have pq := card_union_add_card_inter P Q
  obtain ⟨a,b,e₁,e₃,h,l,ax,by',em,en,cond⟩ :=
    choose (i:=(P ∩ Q).card) pw qw (card_le_card inter_subset_left) vw holes
  refine ⟨a,b,e₁,e₃,ax,by',em,en,P.card+b+e₃-a,w+a-b,w+a+b-(v+e₁+e₃),v+e₁,
    by omega,by omega,by omega,le_rfl,h,l,?_⟩
  omega

#print axioms fit
end FlexBudget
