import ColumnFirst

/-!
The second implication of the column lemma. The prior column is used
only through the lower bound on responses to its region.
-/
namespace FractionalDual.ColumnCore
open Finset Cobertura Contact FractionalDual.Query
variable {α : Type*} [DecidableEq α] {m T : ℕ} {H : Set (Finset α)}
variable {A B C D E F G P Q R J U L V X Y Z : Finset α}

theorem forbid (hp : P7 H) (hr : Resiste H (T+1))
    (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hg : G ∈ H)
    (l : L.card ≤ T) (v : V.card ≤ T)
    (all : ∀ x y, (x ∈ A ∨ y ∈ A) → (x ∈ B ∨ y ∈ B) → (x ∈ C ∨ y ∈ C) →
      (x ∈ E ∨ y ∈ E) → (x ∈ G ∨ y ∈ G) →
      (x ∈ L ∧ y ∈ L) ∨ (x ∈ V ∧ y ∈ V)) : False := by
  obtain ⟨U,hu,ul⟩ := hr L (by omega)
  obtain ⟨W,hw,wv⟩ := hr V (by omega)
  obtain ⟨x,y,a,b,c,e,g,u,w⟩ := ColumnCore.seven hp ha hb hc he hg hu hw
  rcases all x y a b c e g with p | p
  · exact u.elim (fun h => disjoint_left.mp ul h p.1) (fun h => disjoint_left.mp ul h p.2)
  exact w.elim (fun h => disjoint_left.mp wv h p.1) (fun h => disjoint_left.mp wv h p.2)

def lower (H : Set (Finset α)) (A C B : Finset α) (m : ℕ) : Prop :=
  ∀ G ∈ H, Disjoint G (region A C B) →
    6*m < (B ∩ G).card + 2*(A ∩ C).card

theorem side_le (A C B : Finset α) : ((A ∪ C) ∩ B).card ≤ hits A C B := by
  rw [union_inter_distrib_right]
  exact card_union_le _ _

theorem second (hp : P7 H) (hr : Resiste H (3*m+1))
    (size : ∀ F ∈ H, F.card ≤ 4*m) (ha : A ∈ H) (hc : C ∈ H) (hb : B ∈ H)
    (cost : (A ∩ C).card + hits A C B ≤ 3*m)
    (both : 2*(A ∩ C).card + hits A C B ≤ 5*m)
    (prior : lower H A C B m) (he : E ∈ H) (free : Disjoint E (A ∩ C)) :
    6*m < (outer A C B E).card + 2*(A ∩ C).card + hits A C B := by
  by_contra! no
  have side := side_le A C B
  have cap : (region A C B).card ≤ (A ∩ C).card + ((A ∪ C) ∩ B).card := card_union_le ..
  obtain ⟨G,hg,miss,cut⟩ := reply hr (region A C B) (outer A C B E) (by omega)
  have pay := prior G hg miss
  let L := (A ∩ C) ∪ (outer A C B E ∩ G)
  let V := ((A ∪ C) ∩ B) ∪ (G \ B)
  have l := card_union_le (A ∩ C) (outer A C B E ∩ G)
  have v := card_union_le ((A ∪ C) ∩ B) (G \ B)
  have ct := card_sdiff_add_card_inter G B
  rw [inter_comm G B] at ct
  have sg := size G hg
  apply forbid hp hr ha hb hc he hg (L:=L) (V:=V) (by unfold L; omega) (by unfold V; omega)
  intro x y a b c e g
  have gx : x ∈ G → x ∉ region A C B := fun h => disjoint_left.mp miss h
  have gy : y ∈ G → y ∉ region A C B := fun h => disjoint_left.mp miss h
  have ex : x ∈ E → x ∉ A ∩ C := fun h => disjoint_left.mp free h
  have ey : y ∈ E → y ∉ A ∩ C := fun h => disjoint_left.mp free h
  simp only [L,V,region,outer,mem_inter,mem_union,mem_sdiff] at gx gy ex ey ⊢
  grind

#print axioms forbid
#print axioms second
end FractionalDual.ColumnCore
