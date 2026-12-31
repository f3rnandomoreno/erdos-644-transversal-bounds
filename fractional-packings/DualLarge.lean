import DualColumns

/-! The remaining branch of the old four-row inequality of Moreno Ruiz,
§4. The selection of B,D and the two final queries are both explicit. -/
namespace FractionalDual.Query
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {A B C D G : Finset α}
variable {H : Set (Finset α)} {m : ℕ}

def shift (A C B D : Finset α) :=
  ((A ∪ C) ∩ B).card + ((A ∩ C) ∩ D).card

theorem shift_total (A C B D : Finset α) :
    shift A C B D + shift A C D B = charge A C B D := by
  have p : ∀ Z : Finset α, ((A ∪ C) ∩ Z).card + ((A ∩ C) ∩ Z).card =
      (A ∩ Z).card + (C ∩ Z).card := by
    intro Z
    have u : (A ∪ C) ∩ Z = (A ∩ Z) ∪ (C ∩ Z) := by
      ext z
      simp only [mem_inter,mem_union]
      grind
    have i : (A ∩ C) ∩ Z = (A ∩ Z) ∩ (C ∩ Z) := by
      ext z
      simp only [mem_inter]
      grind
    rw [u,i,card_union_add_card_inter]
  have b := p B
  have d := p D
  unfold shift charge
  omega

def firstLarge (A C B D G U : Finset α) :=
  (A ∩ C) ∪ ((B ∩ D) ∩ G) ∪ U

def lastLarge (A C B D G V : Finset α) :=
  ((A ∪ C) ∩ B) ∪ ((A ∩ C) ∩ D) ∪ (G \ B) ∪ V

theorem coverLarge (free : Disjoint G (region A C B)) {U V : Finset α}
    (cut : (B ∩ G) \ D ⊆ U ∪ V) {x y : α}
    (a : x ∈ A ∨ y ∈ A) (c : x ∈ C ∨ y ∈ C) (b : x ∈ B ∨ y ∈ B)
    (d : x ∈ D ∨ y ∈ D) (g : x ∈ G ∨ y ∈ G) :
    (x ∈ firstLarge A C B D G U ∧ y ∈ firstLarge A C B D G U) ∨
    (x ∈ lastLarge A C B D G V ∧ y ∈ lastLarge A C B D G V) := by
  have hx : x ∈ G → x ∉ region A C B := fun h => disjoint_left.mp free h
  have hy : y ∈ G → y ∉ region A C B := fun h => disjoint_left.mp free h
  have sx : x ∈ (B ∩ G) \ D → x ∈ U ∪ V := fun h => cut h
  have sy : y ∈ (B ∩ G) \ D → y ∈ U ∪ V := fun h => cut h
  simp only [region,firstLarge,lastLarge,mem_union,mem_inter,mem_sdiff] at hx hy sx sy ⊢
  grind

set_option maxHeartbeats 1500000 in
theorem large (hp : P7 H) (hr : Resiste H (3*m+1))
    (size : ∀ F ∈ H, F.card ≤ 4*m) (ha : A ∈ H) (hc : C ∈ H) (hb : B ∈ H) (hd : D ∈ H)
    (cols : Consequences H m A C B)
    (hi : 4*m < (A ∩ C).card+(B ∩ D).card)
    (wide : m < 20*charge A C B D)
    (risk : 160*(A ∩ C).card+80*(B ∩ D).card+60*charge A C B D ≤ 481*m)
    (cheap : 2*shift A C B D ≤ charge A C B D) : False := by
  have x : (A ∩ C).card + shift A C B D < 2*m := by omega
  have z : (region A C B).card ≤ (A ∩ C).card+((A ∪ C) ∩ B).card := card_union_le ..
  have l : ((A ∪ C) ∩ B).card ≤ shift A C B D := Nat.le_add_right ..
  obtain ⟨G,hg,free,bnd⟩ := reply hr (region A C B) (B ∩ D) (by omega)
  have contact := cols.first G hg free
  have first : (A ∩ C).card+((B ∩ D) ∩ G).card ≤ 3*m := by omega
  have gb := card_sdiff_add_card_inter G B
  rw [inter_comm G B] at gb
  have rest := card_sdiff_add_card_inter (B ∩ G) D
  have k : (B ∩ G) ∩ D = (B ∩ D) ∩ G := by
    ext i
    simp only [mem_inter]
    grind
  rw [k] at rest
  have sz := size G hg
  have last : shift A C B D + (G \ B).card ≤ 3*m := by omega
  have total : (A ∩ C).card+((B ∩ D) ∩ G).card+(shift A C B D+(G \ B).card)+
      ((B ∩ G) \ D).card ≤ 2*(3*m) := by omega
  refine twoQueries hp hr ha hc hb hd hg ((B ∩ G) \ D)
    (firstLarge A C B D G) (lastLarge A C B D G) _ _
    (fun U => tresCard ..) ?_ (fun _ _ h _ _ => coverLarge free h) first last total
  intro V
  exact (card_union_le _ _).trans (Nat.add_le_add_right (tresCard ..) _)

#print axioms shift_total
#print axioms coverLarge
#print axioms large
end FractionalDual.Query
