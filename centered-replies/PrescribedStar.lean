import StarStart
import StarCapacity

/-!
For a prescribed distant pair, some row missing their intersection
has linearly many points outside their union. This proof uses neither
a six-row minimum nor a four-row pressure hypothesis.
Research directed by Fernando Moreno Ruiz.
-/
namespace PrescribedStar
open Finset Cobertura ThreeStars
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B I Y : Finset α} {k T t w : ℕ}

theorem anchor (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (ha : A∈H) (ay : A ⊆ Y) (cy : Y.card=k+T+t)
    (ia : I ⊆ A) (small : I.card+T ≤ k)
    (esc : ∀ F ∈ H, Disjoint F I → (F \ Y).card ≤ w) :
    4*T ≤ 3*k+2*t+3*w+2 := by
  by_contra! no
  let u := (k+w+1)/2
  have ka := un _ ha
  obtain ⟨F,f,U,V,iu,ua,vy,di,a,b,holes,cu,cv⟩ :=
    ThreeStars.first (u:=u) hr un ka ay cy ia (by unfold u; omega) (by unfold u; omega) tk
  have bound := esc F f (di.mono_right (iu.trans subset_union_left))
  obtain ⟨a0,a1,a2,a3,vq,vs,c2,c3,zero,one,sum,q,s,last,c02,c13,c03,c12,space⟩ :=
    StarBudget.fit (t:=t) tk (by omega) (show u=(k+w+1)/2 from rfl) holes bound
  rw [← cu] at one
  rw [← cv] at last space
  exact ThreeStars.complete hp hr ha ka ay cy esc f iu ua vy di
    (by lia) one sum q s last c02 c13 c03 c12 space

theorem pair (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (ha : A∈H) (hb : B∈H) (far : (A ∩ B).card+T ≤ k)
    (rank : k ≤ 2*T) :
    ∃ G ∈ H, Disjoint G (A ∩ B) ∧
      4*T ≤ 3*k+2*(k-T-(A ∩ B).card)+3*(G \ (A ∪ B)).card+2 := by
  have ka := un _ ha
  have kb := un _ hb
  have cnt := card_union_add_card_inter A B
  obtain ⟨U,u,ui⟩ := hr (A ∩ B) (by omega)
  by_contra! no
  let w := (4*T-(3*k+2*(k-T-(A ∩ B).card)+3))/3
  have fail := no U u ui
  have bound : ∀ F ∈ H, Disjoint F (A ∩ B) → (F \ (A ∪ B)).card ≤ w := by
    intro F f fi
    have := no F f fi
    unfold w
    omega
  have hi := anchor (t:=k-T-(A ∩ B).card) hp hr un tk ha subset_union_left
    (by omega) inter_subset_left far bound
  unfold w at hi
  omega

#print axioms anchor
#print axioms pair
end PrescribedStar
