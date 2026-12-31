import DualIncidence

namespace FractionalDual.Query
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {A B C D E F G : Finset α}
variable {H : Set (Finset α)} {T : ℕ}

theorem seven (hp : P7 H)
    (a : A ∈ H) (b : B ∈ H) (c : C ∈ H) (d : D ∈ H)
    (e : E ∈ H) (f : F ∈ H) (g : G ∈ H) :
    ∃ x y : α, (x ∈ A ∨ y ∈ A) ∧ (x ∈ B ∨ y ∈ B) ∧ (x ∈ C ∨ y ∈ C) ∧
      (x ∈ D ∨ y ∈ D) ∧ (x ∈ E ∨ y ∈ E) ∧ (x ∈ F ∨ y ∈ F) ∧ (x ∈ G ∨ y ∈ G) := by
  let S : Finset (Finset α) := {A,B,C,D,E,F,G}
  have sub : (S : Set (Finset α)) ⊆ H := by
    intro i hi
    simp only [S,mem_coe,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have n : S.card ≤ 7 := by
    have sa := card_insert_le A ({B,C,D,E,F,G} : Finset (Finset α))
    have sb := card_insert_le B ({C,D,E,F,G} : Finset (Finset α))
    have sc := card_insert_le C ({D,E,F,G} : Finset (Finset α))
    have sd := card_insert_le D ({E,F,G} : Finset (Finset α))
    have se := card_insert_le E ({F,G} : Finset (Finset α))
    have sf := card_insert_le F ({G} : Finset (Finset α))
    rw [card_singleton] at sf
    unfold S
    omega
  obtain ⟨x,y,h⟩ := hp S sub n
  exact ⟨x,y,h A (by simp [S]),h B (by simp [S]),h C (by simp [S]),
    h D (by simp [S]),h E (by simp [S]),h F (by simp [S]),h G (by simp [S])⟩

theorem twoQueries (hp : P7 H) (hr : Resiste H (T+1))
    (a : A ∈ H) (b : B ∈ H) (d : D ∈ H) (e : E ∈ H) (f : F ∈ H)
    (Z : Finset α) (first last : Finset α → Finset α) (u v : ℕ)
    (q1 : ∀ U, (first U).card ≤ u + U.card) (q2 : ∀ V, (last V).card ≤ v + V.card)
    (cover : ∀ U V, Z ⊆ U ∪ V → ∀ x y, (x ∈ A ∨ y ∈ A) → (x ∈ B ∨ y ∈ B) →
      (x ∈ D ∨ y ∈ D) → (x ∈ E ∨ y ∈ E) → (x ∈ F ∨ y ∈ F) →
      ((x ∈ first U ∧ y ∈ first U) ∨ (x ∈ last V ∧ y ∈ last V)))
    (ut : u ≤ T) (vt : v ≤ T) (sum : u+v+Z.card ≤ 2*T) : False := by
  obtain ⟨U,hu,n⟩ := exists_subset_card_eq (s:=Z) (n:=min (T-u) Z.card) (min_le_right ..)
  have tail := card_sdiff_of_subset hu
  obtain ⟨X,hx,dx⟩ := hr (first U) (by have := q1 U; omega)
  obtain ⟨Y,hy,dy⟩ := hr (last (Z \ U)) (by have := q2 (Z \ U); omega)
  obtain ⟨x,y,ha,hb,hd,he,hf,hX,hY⟩ := seven hp a b d e f hx hy
  rcases cover U (Z \ U) (by rw [union_sdiff_of_subset hu]) x y ha hb hd he hf with h|h
  · exact hX.elim (fun p => disjoint_left.mp dx p h.1) (fun p => disjoint_left.mp dx p h.2)
  exact hY.elim (fun p => disjoint_left.mp dy p h.1) (fun p => disjoint_left.mp dy p h.2)

private theorem fourSize (A B C D : Finset α) :
    (A ∪ B ∪ C ∪ D).card ≤ A.card+B.card+C.card+D.card :=
  (card_union_le _ _).trans (Nat.add_le_add_right (tresCard ..) _)

theorem Free.seventh (L : Free A C B D E F) (hp : P7 H) (hr : Resiste H (T+1))
    (a : A ∈ H) (c : C ∈ H) (b : B ∈ H) (d : D ∈ H) (e : E ∈ H) (f : F ∈ H) :
    T < (rich A C B D).card + ((B ∩ D) ∩ E).card + ((A ∩ C) ∩ F).card + (E ∩ F).card := by
  by_contra! h
  obtain ⟨X,hx,dx⟩ := hr (sixSet A C B D E F) (Nat.lt_succ_iff.mpr ((fourSize ..).trans h))
  obtain ⟨x,y,ha,hc,hb,hd,he,hf,hX⟩ := seven hp a c b d e f hx
  obtain ⟨u,v⟩ := L.six ha hc hb hd he hf
  exact hX.elim (fun z => disjoint_left.mp dx z u) (fun z => disjoint_left.mp dx z v)

theorem Free.withoutC (L : Free A C B D E F) (hp : P7 H) (hr : Resiste H (T+1))
    (a : A ∈ H) (b : B ∈ H) (d : D ∈ H) (e : E ∈ H) (f : F ∈ H)
    (cap : (side A B D).card+((B ∩ D) ∩ F).card+(A ∩ E).card ≤ T)
    (total : 2*(side A B D).card + ((B ∩ D) ∩ E).card+(A ∩ E).card+F.card ≤ 2*T) :
    T < (side A B D).card+((B ∩ D) ∩ E).card+(A ∩ F).card := by
  by_contra! h
  refine twoQueries hp hr a b d e f (E ∩ F) (omitC1 A B D E F) (omitC2 A B D E F)
    _ _ (fun U => fourSize ..) (fun V => fourSize ..)
    (fun U V z _ _ => L.omitC z) h cap ?_
  have sub : (A ∩ F) ∪ ((B ∩ D) ∩ F) ∪ (E ∩ F) ⊆ F := by
    intro i hi
    simp only [mem_union,mem_inter] at hi
    grind
  have af : Disjoint (A ∩ F) ((B ∩ D) ∩ F) := by
    rw [disjoint_left]
    intro i hi hj
    have := L.localFacts i
    simp only [mem_inter] at hi hj
    grind
  have ef : Disjoint ((A ∩ F) ∪ ((B ∩ D) ∩ F)) (E ∩ F) := by
    rw [disjoint_left]
    intro i hi hj
    have := L.localFacts i
    simp only [mem_union,mem_inter] at hi hj
    grind
  have bound := card_le_card sub
  rw [card_union_of_disjoint ef,card_union_of_disjoint af] at bound
  omega

theorem Free.withoutA (L : Free A C B D E F) (hp : P7 H) (hr : Resiste H (T+1))
    (c : C ∈ H) (b : B ∈ H) (d : D ∈ H) (e : E ∈ H) (f : F ∈ H)
    (first : (side C B D).card+((B ∩ D) ∩ E).card+(C ∩ F).card ≤ T)
    (last : (side C B D).card+(B ∩ D).card+(C ∩ E).card ≤ T+((B ∩ D) ∩ E).card)
    (total : 2*(side C B D).card+(B ∩ D).card+(C ∩ F).card+(C ∩ E).card+(E ∩ F).card ≤
      2*T+((E ∩ F) ∩ C).card) : False := by
  have k := card_sdiff_add_card_inter (B ∩ D) E
  have j := card_sdiff_add_card_inter (E ∩ F) C
  refine twoQueries hp hr c b d e f ((E ∩ F) \ C) (omitA1 C B D E F) (omitA2 C B D E)
    _ _ (fun U => fourSize ..) (fun V => fourSize ..)
    (fun U V z _ _ => L.omitA z) first (by omega) (by omega)

#print axioms Free.seventh
#print axioms Free.withoutC
#print axioms Free.withoutA
end FractionalDual.Query
