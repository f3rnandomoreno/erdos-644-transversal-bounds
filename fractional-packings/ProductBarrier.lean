import ProductClasses

/-! The seven-row extraction is adapted from DualProbes.lean in the same project. -/
namespace FractionalDual.Query.Product
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F G X Y : Finset α} {m : ℕ}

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

theorem leftSize (A F : Finset α) : (A ∩ F).card + (F \ A).card = F.card := by
  have eq := card_sdiff_add_card_inter F A
  rw [inter_comm F A] at eq
  omega

/-- After preparing F, it suffices to cover pairs from the touching
part of A and the remaining part of F. -/
theorem barrier (hp : P7 H) (hr : Resiste H (3*m+1))
    (a : A ∈ H) (b : B ∈ H) (d : D ∈ H) (e : E ∈ H) (f : F ∈ H)
    (L : Prepared A B D E F m)
    (capX : (common B D E).card + (A ∩ F).card + X.card ≤ 3*m)
    (capY : Y.card ≤ 3*m)
    (cover : ∀ x ∈ touch A B D E, ∀ y ∈ F \ A,
      (x ∈ B ∨ y ∈ B) → (x ∈ D ∨ y ∈ D) → (x ∈ E ∨ y ∈ E) → together X Y x y) :
    False := by
  let U := common B D E ∪ (A ∩ F) ∪ X
  have fit : U.card ≤ 3*m := (tresCard ..).trans capX
  have orient (x y : α) (ha : x ∈ A ∨ y ∈ A) (hb : x ∈ B ∨ y ∈ B)
      (hd : x ∈ D ∨ y ∈ D) (he : x ∈ E ∨ y ∈ E) (yf : y ∈ F) : together U Y x y := by
    have yw := disjoint_left.mp L.fw yf
    have yk := disjoint_left.mp L.fk yf
    by_cases ya : y ∈ A
    · have xk : x ∈ common B D E := by
        simp only [common, touch, mem_inter, mem_union] at yw ⊢
        grind
      exact .inl ⟨mem_union_left _ (mem_union_left _ xk),
        mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨ya,yf⟩))⟩
    have xw : x ∈ touch A B D E := by
      simp only [common, touch, mem_inter, mem_union] at yk ⊢
      grind
    rcases cover _ xw _ (mem_sdiff.mpr ⟨yf,ya⟩) hb hd he with h|h
    · exact .inl ⟨mem_union_right _ h.1, mem_union_right _ h.2⟩
    exact .inr h
  obtain ⟨M, hm, md⟩ := hr U (by omega)
  obtain ⟨N, hn, nd⟩ := hr Y (by omega)
  obtain ⟨x,y,ha,hb,hd,he,hf,hM,hN⟩ := seven hp a b d e f hm hn
  have hit : together U Y x y := by
    rcases hf with h|h
    · rcases orient y x ha.symm hb.symm hd.symm he.symm h with h'|h'
      · exact .inl h'.symm
      exact .inr h'.symm
    exact orient x y ha hb hd he h
  rcases hit with h|h
  · exact hM.elim (fun p => disjoint_left.mp md p h.1) (fun p => disjoint_left.mp md p h.2)
  exact hN.elim (fun p => disjoint_left.mp nd p h.1) (fun p => disjoint_left.mp nd p h.2)

/-- The only remaining case is when the two sides together exceed the
second budget. This frees room in the first budget for the copied part. -/
theorem overflow (hp : P7 H) (hr : Resiste H (3*m+1))
    (a : A ∈ H) (b : B ∈ H) (d : D ∈ H) (e : E ∈ H) (f : F ∈ H)
    (L : Prepared A B D E F m) (km : (common B D E).card ≤ m) :
    3*m < (touch A B D E).card + (F \ A).card := by
  by_contra! h
  refine barrier hp hr a b d e f L (X := ∅) (Y := touch A B D E ∪ (F \ A))
    (by have := L.small; rw [card_empty]; omega) ((card_union_le ..).trans h) ?_
  intro x hx y hy _ _ _
  exact .inr ⟨mem_union_left _ hx, mem_union_right _ hy⟩

#print axioms barrier
#print axioms overflow
end FractionalDual.Query.Product
