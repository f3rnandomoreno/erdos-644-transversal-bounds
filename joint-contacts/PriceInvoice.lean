import PriceCentre

/-!
The opposite pair is chosen after Y. Then every valid test is priced
using this pair, even if its test set is itself chosen after the pair.
Research directed by Fernando Moreno Ruiz.
-/
namespace ContactPrice
open Finset Cobertura Seis Amplitud TripleCharge Positive
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z : Finset α} {k T a b t d m e z r : ℕ} {R : Lista α}

variable {X Y : Finset α}

structure Costs (B C U Y : Finset α) (a b e r : ℕ) : Prop where
  common : r ≤ (B ∩ C ∩ U).card
  left : 0 < r → r+a ≤ (B ∩ U).card
  right : 0 < r → r+a ≤ (C ∩ U).card+e
  both : 0 < r → 2*r+2*a ≤ (B ∩ C ∩ U).card+U.card+e
  sum : 0 < r → 2*r+2*a+b ≤ (B ∩ C).card+U.card+e+(Y \ (B ∩ C)).card

theorem invoice (hr : Resiste H (T+1)) (one : Row H A I Z B T a)
    (two : Row H A I Z C T (a-e)) (sf : Safe H A I Z B C)
    (pr : Priority (B ∩ C) V Y b) (sub : U ⊆ V) (mask : Test H A I Z U r) :
    Costs B C U Y a b e r := by
  refine ⟨mask _ ⟨B,C,sf,rfl⟩,fun p => mask.individual p hr one,?_,?_,?_⟩
  · intro p
    have := mask.individual p hr two
    omega
  · intro p
    have := mask.paired p hr one two
    omega
  intro p
  have := mask.total p hr one two sf pr sub
  omega

structure Chosen (H : Set (Finset α)) (A I J Z B C D E X Y : Finset α)
    (k T a b : ℕ) : Prop where
  first : Safe H A I Z B C
  second : Safe H A J Z D E
  avoidX : Disjoint (B ∩ C) X
  avoidY : Disjoint (D ∩ E) Y
  priority : Priority (B ∩ C) (D ∩ E) Y b
  live : k+Z.card+a < T+(B ∩ C ∩ (D ∪ E)).card ∨
         k+Z.card+b < T+(D ∩ E ∩ (B ∪ C)).card
  every : ∀ U ⊆ D ∩ E, ∀ r, Test H A I Z U r →
    Costs B C U Y a b (bill A B Z X).card r

theorem choose (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ha : A ∈ H) (tk : T ≤ k) (part : I ∪ J = A)
    (l : k+I.card+Z.card+a ≤ 2*T) (s : k+J.card+Z.card+b ≤ 2*T) :
    ∃ B, Row H A I Z B T a ∧ (A ∩ B).card ≤ k-T ∧
     ∀ X : Finset α, (bill A B Z X).card ≤ a →
      ∃ C, Safe H A I Z B C ∧ Disjoint (B ∩ C) X ∧
       ∀ Y : Finset α, Y.card ≤ b →
        ∃ D E, Chosen H A I J Z B C D E X Y k T a b := by
  have ia : I ⊆ A := part ▸ (subset_union_left : I ⊆ I ∪ J)
  have ja : J ⊆ A := part ▸ (subset_union_right : J ⊆ I ∪ J)
  obtain ⟨B,one,f⟩ := sufficient hr un ha tk ia l
  have rev := supply hr un ha tk ja s
  refine ⟨B,one,f,?_⟩
  intro X x
  obtain ⟨C,c,dx,_,two⟩ := nextRow hr un ha tk ia l one x
  refine ⟨C,c,dx,?_⟩
  intro Y y
  obtain ⟨D,E,v,pr⟩ := priority rev (B ∩ C) y
  refine ⟨D,E,c,v,dx,pr.1,pr,?_,fun _ sub _ m => invoice hr one two c pr sub m⟩
  have := Positive.live hp hr ha part.ge c.basic v.basic
  omega

#print axioms invoice
#print axioms choose
end ContactPrice
