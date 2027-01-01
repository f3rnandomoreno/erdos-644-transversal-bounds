import PositiveLive

/-!
No minimizing hypothesis on the displayed four rows. A low trace
total increases the required fourfold intersection.
Research directed by Fernando Moreno Ruiz.
-/
open Finset Cobertura Seis Amplitud TripleCharge
namespace Positive
variable {α : Type*} [DecidableEq α] {H G : Set (Finset α)}
variable {A B C D E F P L J Z W Q V U I X Y : Finset α} {k T t r q a b d m : ℕ} {R : Lista α}

def separate (A B C : Finset α) : Prop := Disjoint (B ∩ C) A

set_option maxHeartbeats 1200000 in
theorem tripleFloor (hr : Resiste H (T+1)) (mn : Minima H R) (pos : 0 < (quad R).card)
    (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H) (hd : D ∈ H)
    (bc : separate A B C) (bd : separate A B D) (cd : separate A C D) :
    T + (quad R).card ≤ (A ∩ B).card + (A ∩ C).card + (A ∩ D).card + (B ∩ C ∩ D).card := by
  let L := A ∩ B ∪ A ∩ C ∪ A ∩ D ∪ (B ∩ C ∩ D)
  have data (x : α) : five A A B C D x ≤ 3 ∧ (x ∈ L ↔ five A A B C D x = 3) := by
    have h := (disjoint_left.mp bc) (a:=x)
    have i := (disjoint_left.mp bd) (a:=x)
    have j := (disjoint_left.mp cd) (a:=x)
    simp only [L,mem_union,mem_inter,five,grado,ind] at h i j ⊢
    clear * - h i j
    split_ifs <;> grind
  have hl : L ∈ centres H := ⟨A,ha,A,ha,B,hb,C,hc,D,hd,fun x => (data x).1,fun x => (data x).2⟩
  exact (floorSize hr mn pos hl).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (tresCard ..) _))

theorem fourPrice (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (mn : Minima H R) (pos : 0 < (quad R).card)
    (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H) (hd : D ∈ H) (he : E ∈ H)
    (bc : separate A B C) (bd : separate A B D) (be : separate A B E)
    (cd : separate A C D) (ce : separate A C E) (de : separate A D E) :
    3*(T+(quad R).card) ≤ k +
      2*((A ∩ B).card+(A ∩ C).card+(A ∩ D).card+(A ∩ E).card) +
      2*(B ∩ C ∩ D ∩ E).card := by
  have f := tripleFloor hr mn pos ha hb hc hd bc bd cd
  have g := tripleFloor hr mn pos ha hb hc he bc be ce
  have h := tripleFloor hr mn pos ha hb hd he bd be de
  let X := B ∩ C ∩ D
  let Y := B ∩ C ∩ E
  let Z := B ∩ D ∩ E
  have xy : X ∩ Y = B ∩ C ∩ D ∩ E := by
    ext x; simp only [X,Y,mem_inter]; tauto
  have yz : (X ∪ Y) ∩ Z = B ∩ C ∩ D ∩ E := by
    ext x; simp only [X,Y,Z,mem_inter,mem_union]; tauto
  have fit : X ∪ Y ∪ Z ⊆ B \ A := by
    intro x hx
    have n := (disjoint_left.mp bc) (a:=x)
    have p := (disjoint_left.mp bd) (a:=x)
    simp only [X,Y,Z,mem_union,mem_inter,mem_sdiff] at hx n p ⊢
    tauto
  have sum := card_union_add_card_inter X Y
  have sum' := card_union_add_card_inter (X ∪ Y) Z
  rw [xy] at sum
  rw [yz] at sum'
  have lim := card_le_card fit
  have sz := card_sdiff_add_card_inter B A
  rw [inter_comm,un B hb] at sz
  unfold X Y at sum
  unfold X Y Z at sum' lim
  omega

theorem fourGain {ρ δ : ℕ} (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (mn : Minima H R) (pos : 0 < (quad R).card)
    (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H) (hd : D ∈ H) (he : E ∈ H)
    (bc : separate A B C) (bd : separate A B D) (be : separate A B E)
    (cd : separate A C D) (ce : separate A C E) (de : separate A D E)
    (rk : k=4*d+m) (bud : T=3*d+m) (slack : (quad R).card+ρ=3*d)
    (small : (A ∩ B).card+(A ∩ C).card+(A ∩ D).card+(A ∩ E).card+δ ≤ 4*d) :
    2*(quad R).card+2*m+2*δ ≤ 2*(B ∩ C ∩ D ∩ E).card+ρ := by
  have := fourPrice hr un mn pos ha hb hc hd he bc bd be cd ce de
  omega

#print axioms tripleFloor
#print axioms fourPrice
#print axioms fourGain
end Positive
