import PositiveLive

/-!
Both exterior contact families are defined independently of a
minimizing six-list. The first direction of projection only needs
one small pair on the other side.
Research directed by Fernando Moreno Ruiz.
-/
open Finset Cobertura Seis Amplitud TripleCharge
namespace Positive
variable {α : Type*} [DecidableEq α] {H G : Set (Finset α)}
variable {A B C D E F P L J Z W Q V U I X Y : Finset α} {k T t r q a b d m : ℕ} {R : Lista α}

theorem split (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (mn : Minima H R) (pos : 0 < (quad R).card) (ha : A ∈ H)
    (rk : k=4*d+m) (bud : T=3*d+m) (sum : a+b=m)
    (part : I ∪ J = A) (ci : I.card=2*d+b) (cj : J.card=2*d+a) :
    Resiste (contacts H A I) (a+1) ∧ Resiste (contacts H A J) (b+1) ∧
    (∀ U ∈ contacts H A I, (quad R).card+b ≤ U.card) ∧
    (∀ V ∈ contacts H A J, (quad R).card+a ≤ V.card) ∧
    ∀ B C D E, admissiblePair H A I B C → admissiblePair H A J D E →
      (quad R).card ≤ (B ∩ C ∩ (D ∩ E)).card ∧
        (d+a < (B ∩ C ∩ (D ∪ E)).card ∨ d+b < (D ∩ E ∩ (B ∪ C)).card) := by
  have ia : I ⊆ A := part ▸ (subset_union_left : I ⊆ I ∪ J)
  have ja : J ⊆ A := part ▸ (subset_union_right : J ⊆ I ∪ J)
  have l := contactsResist (t:=a) hr un (by omega) (by omega) ha ia
  have s := contactsResist (t:=b) hr un (by omega) (by omega) ha ja
  refine ⟨l,s,?_,?_,?_⟩
  · intro U hu
    obtain ⟨V,hv,small,_⟩ := prioridad s (Subset.refl U)
    have := contactsCross mn ha part.ge hu hv
    omega
  · intro V hv
    obtain ⟨U,hu,small,_⟩ := prioridad l (Subset.refl V)
    rw [inter_comm] at small
    have := contactsCross mn ha part.ge hu hv
    omega
  intro B C D E f g
  have h := live hp hr ha part.ge f g
  exact ⟨contactsCross mn ha part.ge ⟨B,C,f,rfl⟩ ⟨D,E,g,rfl⟩,by omega⟩

theorem confinedFamily (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ha : A ∈ H) (part : I ∪ J = A) (tk : T ≤ k) (cap : k+J.card+b ≤ 2*T)
    (ab : admissiblePair H A I B C) (small : I.card + (B ∩ C).card ≤ T) :
    Resiste {W | ∃ V ∈ contacts H A J, W = V ∩ ((B ∪ C) \ A)} (b+1) ∧
    ∀ V ∈ contacts H A J, T < J.card+(V ∩ ((B ∪ C) \ A)).card := by
  have ja : J ⊆ A := part ▸ (subset_union_right : J ⊆ I ∪ J)
  refine ⟨?_,fun _ v => confinedContact hp hr ha part.ge ab small v⟩
  intro Z zs
  obtain ⟨V,hv,miss⟩ := contactsResist hr un tk cap ha ja Z zs
  exact ⟨_,⟨V,hv,rfl⟩,miss.mono_left inter_subset_left⟩

#print axioms split
#print axioms confinedFamily
end Positive
