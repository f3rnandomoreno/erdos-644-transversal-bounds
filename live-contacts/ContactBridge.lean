import Triangle
import SpreadBridge

/-!
Contacts of replies outside the prescribed fourth row.
The three-row inequality is combined with a common veto on the fourth
row and a genuine transversal coming from the remaining live points.
Fernando Moreno Ruiz, project lead.
-/

namespace ContactBridge
open Finset Cobertura CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D F G Z Y : Finset α} {K : Frame α} {k T : ℕ}

/-- The two contacts on D fit inside the same a-set. The triangle
inequality forces an additional contact outside D. -/
private theorem numeric {a p q r h w : ℕ}
    (inD : q ≤ a) (inD' : r ≤ a) (both : q+r ≤ a+h) (hh : h ≤ a)
    (out : p=w+h) (room : T ≤ 3*a)
    (alt : 125*T+75*h < 225*max p (max q r) ∨
      125*T+150*h+75*min p (min q r) < 150*(p+q+r)) :
    5*T < 6*w + 9*a := by
  rcases alt with first|second <;> omega

/-- This lower bound does not require the first three rows, only one
prescribed row D and the two replies to a common veto inside D. -/
theorem exterior (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (d : D ∈ H) (sub : Z ⊆ D) (room : T ≤ 3*(k-Z.card))
    (f : F ∈ H) (fz : Disjoint F Z) (g : G ∈ H) (gz : Disjoint G Z) :
    5*T < 6*((F ∩ G) \ D).card + 9*(k-Z.card) := by
  have cap : (D ∩ G) ∪ (D ∩ F) ⊆ D \ Z := by
    intro x h
    rcases mem_union.mp h with hg|hf
    · obtain ⟨xd,xg⟩ := mem_inter.mp hg
      exact mem_sdiff.mpr ⟨xd,disjoint_left.mp gz xg⟩
    obtain ⟨xd,xf⟩ := mem_inter.mp hf
    exact mem_sdiff.mpr ⟨xd,disjoint_left.mp fz xf⟩
  have n : ((D ∩ G) ∪ (D ∩ F)).card ≤ k-Z.card := by
    have := card_le_card cap
    rwa [card_sdiff_of_subset sub,un D d] at this
  have q := (card_le_card (show D ∩ G ⊆ _ from subset_union_left)).trans n
  have r := (card_le_card (show D ∩ F ⊆ _ from subset_union_right)).trans n
  have count := card_union_add_card_inter (D ∩ G) (D ∩ F)
  have cut : D ∩ G ∩ (D ∩ F) = D ∩ F ∩ G := by
    ext x
    simp only [mem_inter]
    grind
  rw [cut] at count
  have h := (card_le_card (show D ∩ F ∩ G ⊆ _ from inter_subset_left)).trans r
  have split := card_sdiff_add_card_inter (F ∩ G) D
  rw [inter_comm (F ∩ G) D,← inter_assoc] at split
  exact numeric q r (by omega) h split.symm room
    (Contact.triangle hp hr un rank (le_refl (125*T)) d f g)

/-- Whenever the live trace of a pair of replies gives a transversal
together with Z, a small live intersection forces a large joint contact
outside both D and the chosen support Y. -/
theorem payment (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (d : D ∈ H) (sub : Z ⊆ D) (room : T ≤ 3*(k-Z.card))
    (f : F ∈ H) (fz : Disjoint F Z) (g : G ∈ H) (gz : Disjoint G Z)
    (hit : Hits H (Z ∪ (F ∩ G ∩ Y))) :
    14*T+9 < 15*(F ∩ G ∩ Y).card + 6*((F ∩ G) \ (D ∪ Y)).card + 9*k := by
  have paid := exterior hp hr un rank d sub room f fz g gz
  have cover := (lower_of_hits hr hit).trans (card_union_le _ _)
  have z := card_le_card sub
  rw [un D d] at z
  have cut : (F ∩ G) \ D ⊆ (F ∩ G ∩ Y) ∪ ((F ∩ G) \ (D ∪ Y)) := by
    intro x hx
    simp only [mem_inter,mem_union,mem_sdiff] at hx ⊢
    grind
  have l := (card_le_card cut).trans (card_union_le _ _)
  omega

/-- Both the live side and the entire union of the initial triple
are permitted as supports. Enlarging the live side moves points from
the second term to the more expensive first term. -/
theorem joint (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (j : SpreadBridge.Joint H K k T)
    (f : F ∈ H) (fz : Disjoint F (cut K K.d))
    (g : G ∈ H) (gz : Disjoint G (cut K K.d))
    (cover : side K K.d ⊆ Y) :
    14*T+9 < 15*(F ∩ G ∩ Y).card + 6*((F ∩ G) \ (K.d ∪ Y)).card + 9*k := by
  obtain ⟨rows,_,_,_,_,_,cost,_,_,_,pair,_⟩ := j
  unfold SpreadBridge.reserve at cost
  have room : T ≤ 3*(k-(cut K K.d).card) := by omega
  have h := (pair F f fz G g gz).2
  apply payment hp hr un (by omega) rows.2.2.2 (show cut K K.d ⊆ K.d from inter_subset_right)
    room f fz g gz
  intro L l
  obtain ⟨x,hx⟩ := h L l
  exact ⟨x,(inter_subset_inter (Subset.refl _) (union_subset_union (Subset.refl _)
    (inter_subset_inter (Subset.refl _) cover))) hx⟩

#print axioms exterior
#print axioms payment
#print axioms joint
end ContactBridge
