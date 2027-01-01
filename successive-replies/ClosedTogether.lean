import ClosedWitness

/-!
Several tests, several widths, one exceptional transversal. Each test
is reconsidered in the current residual family. Enlarging the common
veto preserves the evidence from the other tests.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock.Closed
open Finset Cobertura Escape
variable {α : Type*} [DecidableEq α] {M : Set (Finset α)}
variable {r h b N c w k T q j e s t v : ℕ} {Y L E D S F G R X W : Finset α}
variable {P Q : Finset α → Prop}

def Permitted (P : Finset α → Prop) (s n : ℕ) :=
  ∃ I : Finset α → ℕ → ℕ → Prop, I ∅ s n ∧
  (∀ X Y, X ⊆ Y → ∀ a z, I X a z → I Y a z) ∧
  ∀ X a z, I X a z → ¬P X →
    ∃ Y d u, X ⊆ Y ∧ Y.card + d ≤ X.card + a ∧ u < z ∧ I Y d u

omit [DecidableEq α] in
theorem Permitted.combine (hp : Permitted P s r) (hq : Permitted Q t v) :
    Permitted (fun X => P X ∧ Q X) (s+t) (r+v) := by
  obtain ⟨I,ini,inc,left⟩ := hp
  obtain ⟨J,base,grow,right⟩ := hq
  let K := fun (X : Finset α) (a z : ℕ) =>
    ∃ b c m n, a=b+c ∧ z=m+n ∧ I X b m ∧ J X c n
  refine ⟨K,⟨s,t,r,v,rfl,rfl,ini,base⟩,?_,?_⟩
  · intro X Y xy a z state
    obtain ⟨b,c,m,n,ab,mn,f,g⟩ := state
    exact ⟨b,c,m,n,ab,mn,inc X Y xy b m f,grow X Y xy c n g⟩
  intro X a z state bad
  obtain ⟨b,c,m,n,ab,mn,f,g⟩ := state
  rcases not_and_or.mp bad with no|no
  · obtain ⟨Y,d,u,xy,size,down,after⟩ := left X b m f no
    exact ⟨Y,d+c,u+n,xy,by omega,by omega,d,c,u,n,rfl,rfl,after,grow X Y xy c n g⟩
  · obtain ⟨Y,d,u,xy,size,down,after⟩ := right X c n g no
    exact ⟨Y,b+d,m+u,xy,by omega,by omega,b,d,m,u,rfl,rfl,inc X Y xy b m f,after⟩

omit [DecidableEq α] in
theorem Permitted.finish (hp : Permitted P s r) : ∃ X, X.card ≤ s ∧ P X := by
  obtain ⟨I,ini,_,advance⟩ := hp
  suffices ∀ z, ∀ X a, I X a z → ∃ Y, Y.card ≤ X.card+a ∧ P Y by
    simpa using this r ∅ s ini
  intro z
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    intro X a state
    by_cases ok : P X
    · exact ⟨X,by omega,ok⟩
    obtain ⟨Y,d,u,_,size,down,after⟩ := advance X a z state ok
    obtain ⟨W,fee,good⟩ := ih u down Y d after
    exact ⟨W,by omega,good⟩

theorem Record.relax {A B : Finset α} {n u : ℕ}
    (st : Record M L X A B n u h b) (xy : X ⊆ Y) :
    Record M L Y A B n u h b := by
  refine ⟨st.once,st.twice,st.val,fun F f d => st.avoid _ f (d.mono_right xy),?_⟩
  intro G g d
  obtain ⟨E,z,y⟩ := st.future G g (d.mono_right xy)
  exact ⟨E,z,fun R o r => y R o (r.mono_right xy)⟩

theorem test (M : Set (Finset α)) {ok : ℕ → ℕ → Prop} {p : ℕ → ℕ}
    (cap : ∀ i < N, ∀ s t, ok s t → s+i*t ≤ p i)
    (mass : 2*L.card + loss b (N+1) < (N+1)*h) :
    Permitted (fun X => Stable (Replies M X) L h b ok) (total p N) N := by
  let I := fun (X : Finset α) (a z : ℕ) =>
    ∃ A B n u, Record M L X A B n u h b ∧ n+z=N ∧ z*u+total p z=a
  refine ⟨I,⟨∅,∅,0,0,start M L h b,by simp,by simp⟩,?_,?_⟩
  · intro X Y xy a z state
    obtain ⟨A,B,n,u,f,e,g⟩ := state
    exact ⟨A,B,n,u,f.relax xy,e,g⟩
  intro X a z state bad
  obtain ⟨A,B,n,u,f,e,g⟩ := state
  unfold Stable at bad
  push Not at bad
  obtain ⟨F,ff,P,pl,hp,s,t,ok',fail⟩ := bad
  obtain ⟨Y,C,D,xy,price,new⟩ := extend f ff pl hp fail
  cases z with
  | zero =>
    have cl := card_le_card new.once
    have dl := card_le_card new.twice
    have bound := new.val
    simp only [Nat.add_zero] at e
    subst n
    omega
  | succ z =>
    refine ⟨Y,z*(u+t)+total p z,z,xy,?_,by omega,C,D,n+1,u+t,new,by omega,rfl⟩
    have cut := cap z (by omega) s t ok'
    rw [Nat.succ_mul z u,total] at g
    rw [Nat.mul_add z u t]
    omega

#print axioms Permitted.combine
#print axioms Permitted.finish
#print axioms test
end Lock.Closed
