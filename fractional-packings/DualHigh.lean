import DualReplies
import DualCopy

namespace FractionalDual.Query
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {A B C D E : Finset α}
variable {H : Set (Finset α)} {m x y S : ℕ}

structure High (m x y S : ℕ) : Prop where
  xy : x ≤ y
  high : 4*m < x+y
  risk : (20*S ≤ m ∧ 160*x+80*y+60*S ≤ 481*m) ∨
    (481*m < 160*x+80*y+60*S ∧ 72*x+52*y+31*S ≤ 250*m)

private theorem scale (B : High m x y S) : 25*S < 3*m ∧ x+S ≤ 3*m := by
  rcases B.risk with ⟨p,q⟩|⟨p,q⟩ <;> constructor <;>
    linarith only [p,B.high,q,B.xy,Nat.zero_le S]

private theorem budget (B : High m x y S) {M K a c : ℕ} (co : M ≤ S) (ad : 2*a ≤ 2*c+S)
    (bound : K+3*m ≤ x+y+M) (cuts : a+c+8*m < K+4*x) :
    2*S+K+a ≤ 2*m ∧ S+y+a+c ≤ 3*m+K := by
  obtain ⟨s,_⟩ := scale B
  rcases B.risk with ⟨_,q⟩|⟨_,q⟩ <;> constructor <;>
    linarith only [q,B.xy,s,bound,co,cuts,ad,Nat.zero_le a,Nat.zero_le S]

set_option maxHeartbeats 3600000 in
private theorem finalCost (B : High m x y S) {M N L R K a c u v w g j : ℕ}
    (mn : M+N ≤ S) (lr : L+R ≤ S) (ad : 2*a+R ≤ 2*c+L)
    (bound : K+3*m ≤ x+y+M) (cuts : a+c+8*m < K+4*x)
    (wmax : w=0 ∨ w+3*m ≤ x+K+M+a) (jc : j ≤ c)
    (fit : v+u+g ≤ w+4*m+j) (six : 3*m < N+K+w+g) (skipC : 3*m < L+K+u) :
    (R+K+v ≤ 3*m ∧ 2*R+y+v+c+g ≤ 6*m+j) ∨
    (R+K+v ≤ 3*m+j ∧ R+y+c ≤ 3*m ∧ 2*R+y+K+v+c+g ≤ 6*m+2*j) := by
  obtain ⟨s,_⟩ := scale B
  by_cases easy : R+K+v ≤ 3*m
  · left
    refine ⟨easy, ?_⟩
    rcases B.risk with ⟨p,q⟩|⟨p,q⟩ <;> rcases wmax with w0|w0 <;>
      linarith only [fit,skipC,six,lr,mn,w0,bound,jc,ad,cuts,p,q,B.high,B.xy,s,
        Nat.zero_le L,Nat.zero_le R,Nat.zero_le N,Nat.zero_le M,Nat.zero_le a,Nat.zero_le S]
  right
  have fail := lt_of_not_ge easy
  rcases B.risk with ⟨p,q⟩|⟨p,q⟩ <;> rcases wmax with w0|w0 <;> refine ⟨?_,?_,?_⟩ <;>
    linarith only [fit,skipC,six,lr,mn,w0,bound,jc,ad,cuts,p,q,B.high,B.xy,s,fail,
      Nat.zero_le L,Nat.zero_le R,Nat.zero_le N,Nat.zero_le M,Nat.zero_le a,Nat.zero_le S,Nat.zero_le j]

set_option maxHeartbeats 1500000 in
private theorem oriented (hp : P7 H) (hr : Resiste H (3*m+1))
    (size : ∀ F ∈ H, F.card ≤ 4*m) (ha : A ∈ H) (hc : C ∈ H) (hb : B ∈ H) (hd : D ∈ H)
    (he : E ∈ H) (cost : High m (A ∩ C).card (B ∩ D).card (charge A C B D))
    (ex : Disjoint E (A ∩ C)) (em : Disjoint E (cross A C B D))
    (ad : 2*(A ∩ E).card + (side C B D).card ≤ 2*(C ∩ E).card + (side A B D).card)
    (k : ((B ∩ D) ∩ E).card + 3*m ≤ (A ∩ C).card + (B ∩ D).card + (cross A C B D).card)
    (cuts : (A ∩ E).card + (C ∩ E).card + 8*m <
      ((B ∩ D) ∩ E).card+4*(A ∩ C).card) : False := by
  obtain ⟨lr,mn⟩ := charges A C B D
  have co : (cross A C B D).card ≤ charge A C B D := by omega
  obtain ⟨budget1,budget2⟩ := budget cost co (by omega) k cuts
  let U := ((B ∩ D) ∩ E) ∪ cross A C B D ∪ (A ∩ E)
  have sizeU : U.card ≤ ((B ∩ D) ∩ E).card + (cross A C B D).card + (A ∩ E).card := tresCard ..
  obtain ⟨F,hf,free,w⟩ := reply hr U (A ∩ C) (by omega)
  obtain ⟨d,e⟩ := disjoint_union_right.mp free
  obtain ⟨p,q⟩ := disjoint_union_right.mp d
  have L : Free A C B D E F := ⟨ex,em,p,q,e⟩
  have bound := L.limit
  have six := L.seventh hp hr ha hc hb hd he hf
  have skipC := L.withoutC hp hr ha hb hd he hf (by omega) (by have := size F hf; omega)
  have jc : ((E ∩ F) ∩ C).card ≤ (C ∩ E).card := by
    apply card_le_card
    intro i hi
    simp only [mem_inter] at hi ⊢
    grind
  have ww : ((A ∩ C) ∩ F).card = 0 ∨
      ((A ∩ C) ∩ F).card + 3*m ≤ (A ∩ C).card+((B ∩ D) ∩ E).card+(cross A C B D).card+(A ∩ E).card := by
    omega
  rcases finalCost cost mn lr ad k cuts ww jc (L.secondSize (size F hf)) six skipC
    with ⟨first,total⟩ | ⟨first,second,total⟩
  · exact L.withoutA hp hr hc hb hd he hf first (by omega) (by omega)
  exact L.duplicate hp hr hc hb hd he hf first second (by omega)

/-- Full high branch from P7 and resistance, after the first implication
of the published column lemma has been applied to B and D. -/
theorem high (hp : P7 H) (hr : Resiste H (3*m+1)) (size : ∀ F ∈ H, F.card ≤ 4*m)
    (ha : A ∈ H) (hc : C ∈ H) (hb : B ∈ H) (hd : D ∈ H)
    (cost : High m (A ∩ C).card (B ∩ D).card (charge A C B D))
    (cols : ∀ E ∈ H, Disjoint E (A ∩ C) → Disjoint E (cross A C B D) →
      6*m < (B ∩ E).card+2*(A ∩ C).card ∧ 6*m < (D ∩ E).card+2*(A ∩ C).card) : False := by
  have M := (charges A C B D).2
  obtain ⟨_,cap⟩ := scale cost
  let U := (A ∩ C) ∪ cross A C B D
  have sizeU : U.card ≤ (A ∩ C).card+(cross A C B D).card := card_union_le ..
  obtain ⟨E,he,sep,bnd⟩ := reply hr U (B ∩ D) (by omega)
  obtain ⟨ex,em⟩ := disjoint_union_right.mp sep
  obtain ⟨be,de⟩ := cols E he ex em
  have cuts := firstSize ex em (size E he) be de
  have k : ((B ∩ D) ∩ E).card + 3*m ≤ (A ∩ C).card+(B ∩ D).card+(cross A C B D).card := by
    have := cost.high
    omega
  rcases le_total (2*(A ∩ E).card + (side C B D).card) (2*(C ∩ E).card + (side A B D).card) with h|h
  · exact oriented hp hr size ha hc hb hd he cost ex em h k cuts
  have mc : cross C A B D = cross A C B D := by unfold cross; rw [union_comm C A]
  have cc : charge C A B D = charge A C B D := by unfold charge; omega
  apply oriented hp hr size hc ha hb hd he _ _ _ h
  · rw [inter_comm C A,mc]; exact k
  · rw [inter_comm C A,add_comm (C ∩ E).card]; exact cuts
  · rw [cc,inter_comm C A]; exact cost
  · rw [inter_comm C A]; exact ex
  rw [mc]
  exact em

#print axioms high
end FractionalDual.Query
