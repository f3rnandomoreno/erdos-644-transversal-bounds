import PriceReply

/-!
Select B before the first veto X and C before the second veto Y.
The independent vetoes affect the intersection, not necessarily
every generator. The extra charge records only lost veto sites.
Research directed by Fernando Moreno Ruiz.
-/
namespace ContactPrice
open Finset Cobertura Seis Amplitud TripleCharge Positive
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z : Finset α} {k T a b t d m e z r : ℕ} {R : Lista α}

variable {X Y : Finset α}

def Due (H : Set (Finset α)) (A J B C X Y : Finset α) (q a b d : ℕ) :=
  ∃ D E, admissiblePair H A J D E ∧ Disjoint (D ∩ E) Y ∧
   q ≤ (B ∩ C ∩ (D ∩ E)).card ∧
   (d+a < (B ∩ C ∩ (D ∪ E)).card ∨ d+b < (D ∩ E ∩ (B ∪ C)).card) ∧
   2*q+2*a+b + (d-(A ∩ B).card) ≤
     (B ∩ C).card + (D ∩ E).card + ((B ∩ X) \ A).card + (Y \ (B ∩ C)).card

theorem later (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (mn : Minima H R) (pos : 0 < (quad R).card) (ha : A ∈ H)
    (rk : k=4*d+m) (bud : T=3*d+m) (sum : a+b=m)
    (part : I ∪ J = A) (ci : I.card=2*d+b) (cj : J.card=2*d+a)
    (pair : admissiblePair H A I B C)
    (small : (A ∩ B).card ≤ d) (bill : ((B ∩ X) \ A).card ≤ a)
    (other : (A ∩ C).card ≤ d+((B ∩ X) \ A).card) (veto : Y.card ≤ b) :
    Due H A J B C X Y (quad R).card a b d := by
  obtain ⟨_,rev,_,_,all⟩ := Positive.split hp hr un mn pos ha rk bud sum part ci cj
  obtain ⟨V,⟨D,E,opp,rfl⟩,miss,_,price⟩ := combined hr mn pos ha part.ge pair
    (r:=a+(d-(A ∩ B).card)) (t:=a-((B ∩ X) \ A).card)
    (by omega) (by omega) rev veto
  obtain ⟨q,live⟩ := all B C D E pair opp
  refine ⟨D,E,opp,miss,q,live,?_⟩
  have eq := card_union_add_card_inter (B ∩ C) Y
  have sub := card_sdiff_add_card_inter Y (B ∩ C)
  rw [inter_comm Y (B ∩ C)] at sub
  omega

theorem balanced (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (mn : Minima H R) (pos : 0 < (quad R).card) (ha : A ∈ H)
    (rk : k=4*d+m) (bud : T=3*d+m) (sum : a+b=m)
    (part : I ∪ J = A) (ci : I.card=2*d+b) (cj : J.card=2*d+a) :
    ∃ B ∈ H, Disjoint B I ∧ (A ∩ B).card ≤ d ∧
      ∀ X : Finset α, ((B ∩ X) \ A).card ≤ a →
      ∃ C, admissiblePair H A I B C ∧ Disjoint (B ∩ C) X ∧
       (A ∩ C).card ≤ d+((B ∩ X) \ A).card ∧
       ∀ Y : Finset α, Y.card ≤ b → Due H A J B C X Y (quad R).card a b d := by
  have ia : I ⊆ A := part ▸ (subset_union_left : I ⊆ I ∪ J)
  obtain ⟨B,hb,bi,x⟩ := first hr ia (by omega)
  rw [un _ ha] at x
  refine ⟨B,hb,bi,by omega,?_⟩
  intro X sx
  obtain ⟨C,c,dx,y⟩ := companion (Z:=X) hr hb ia bi (by omega)
  rw [un _ ha] at y
  refine ⟨C,c,dx,by omega,?_⟩
  intro Y sy
  exact later hp hr un mn pos ha rk bud sum part ci cj c (by omega) sx (by omega) sy

#print axioms later
#print axioms balanced
end ContactPrice
