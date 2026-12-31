import ProductBarrier

/-! First product inequality in energy.tex, Section 2. -/
namespace FractionalDual.Query.Product
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B D E F X Y : Finset α} {m : ℕ}

def groups (A B D E F : Finset α) : List (Finset α × Finset α) :=
  [(onlyOne A B D E, (F \ A) ∩ (D ∩ E)),
   (onlyOne A D B E, (F \ A) ∩ (B ∩ E)),
   (onlyOne A E B D, (F \ A) \ ((D ∩ E) ∪ (B ∩ E)))]

theorem mass (ak : Disjoint A (common B D E)) (fk : Disjoint F (common B D E)) :
    2 * (twice A B D E).card + load (groups A B D E F) =
      productCost A B D E + (F \ A).card := by
  have sep : Disjoint ((F \ A) ∩ (D ∩ E)) ((F \ A) ∩ (B ∩ E)) := by
    rw [disjoint_left]
    intro x h g
    apply disjoint_left.mp fk (mem_sdiff.mp (mem_inter.mp h).1).1
    simp only [common, mem_inter] at h g ⊢
    grind
  have count := card_sdiff_add_card_inter (F \ A) ((D ∩ E) ∪ (B ∩ E))
  rw [inter_union_distrib_left, card_union_of_disjoint sep] at count
  obtain ⟨eq, eq'⟩ := charges ak
  simp only [groups, load]
  omega

set_option maxHeartbeats 650000 in
theorem products (fk : Disjoint F (common B D E))
    (ok : ∀ p ∈ groups A B D E F, fits X Y p)
    (x : α) (hx : x ∈ touch A B D E) (y : α) (hy : y ∈ F \ A)
    (hb : x ∈ B ∨ y ∈ B) (hd : x ∈ D ∨ y ∈ D) (he : x ∈ E ∨ y ∈ E) :
    together (twice A B D E ∪ X) (twice A B D E ∪ Y) x y := by
  let V := twice A B D E
  let T := F \ A
  have g : fits X Y (onlyOne A B D E, T ∩ (D ∩ E)) := ok _ (by simp [groups,T])
  have h : fits X Y (onlyOne A D B E, T ∩ (B ∩ E)) := ok _ (by simp [groups,T])
  have j : fits X Y (onlyOne A E B D, T \ ((D ∩ E) ∪ (B ∩ E))) :=
    ok _ (by simp [groups,T])
  by_cases xv : x ∈ V
  · have xy : y ∈ X ∪ Y := by
      by_cases yd : y ∈ D ∩ E
      · exact g.1 (mem_inter.mpr ⟨hy,yd⟩)
      by_cases yb : y ∈ B ∩ E
      · exact h.1 (mem_inter.mpr ⟨hy,yb⟩)
      exact j.1 (mem_sdiff.mpr ⟨hy, fun h => (mem_union.mp h).elim yd yb⟩)
    rcases mem_union.mp xy with l|r
    · exact .inl ⟨mem_union_left _ xv, mem_union_right _ l⟩
    exact .inr ⟨mem_union_left _ xv, mem_union_right _ r⟩
  have classes : x ∈ onlyOne A B D E ∨ x ∈ onlyOne A D B E ∨ x ∈ onlyOne A E B D := by
    simp only [V, twice, touch, onlyOne, mem_union, mem_sdiff, mem_inter] at hx xv ⊢
    grind
  rcases classes with xb|xd|xe
  · apply (mono g (subset_union_right (s₁ := V)) (subset_union_right (s₁ := V))).2 x xb y
    have := (mem_sdiff.mp xb).2
    exact mem_inter.mpr ⟨hy, mem_inter.mpr ⟨hd.resolve_left (fun h => this (mem_union_left _ h)),
      he.resolve_left (fun h => this (mem_union_right _ h))⟩⟩
  · apply (mono h (subset_union_right (s₁ := V)) (subset_union_right (s₁ := V))).2 x xd y
    have := (mem_sdiff.mp xd).2
    exact mem_inter.mpr ⟨hy, mem_inter.mpr ⟨hb.resolve_left (fun h => this (mem_union_left _ h)),
      he.resolve_left (fun h => this (mem_union_right _ h))⟩⟩
  apply (mono j (subset_union_right (s₁ := V)) (subset_union_right (s₁ := V))).2 x xe y
  refine mem_sdiff.mpr ⟨hy, ?_⟩
  have ko := disjoint_left.mp fk (mem_sdiff.mp hy).1
  simp only [common, onlyOne, mem_sdiff, mem_union, mem_inter] at ko xe ⊢
  grind

theorem split (hp : P7 H) (hr : Resiste H (3*m+1))
    (size : ∀ F ∈ H, F.card ≤ 4*m)
    (a : A ∈ H) (b : B ∈ H) (d : D ∈ H) (e : E ∈ H)
    (ak : Disjoint A (common B D E)) (km : (common B D E).card ≤ m) :
    2*m < (common B D E).card + productCost A B D E + largest A B D E := by
  by_contra! h
  obtain ⟨F, f, L⟩ := prepare hr size a ak (by omega)
  have excess := overflow hp hr a b d e f L km
  have bill := mass ak L.fk
  have base := (charges ak).1
  have full := leftSize A F
  have rank := L.rank
  let V := twice A B D E
  let u := 3*m - ((common B D E).card + (A ∩ F).card + V.card)
  let v := 3*m - V.card
  have cu : u + (common B D E).card + (A ∩ F).card + V.card = 3*m := by
    unfold u V
    omega
  have cv : v + V.card = 3*m := by unfold v V; omega
  have bound : ∀ p ∈ groups A B D E F, p.1.card ≤ largest A B D E := by
    intro p hp
    simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl <;> simp only [largest] <;> omega
  obtain ⟨X,Y,x,y,ok⟩ := allocate (groups A B D E F) u v (largest A B D E)
    bound (by unfold V at *; omega)
  refine barrier hp hr a b d e f L (X := V ∪ X) (Y := V ∪ Y)
    (by have := card_union_le V X; omega) (by have := card_union_le V Y; omega) ?_
  exact products L.fk ok

#print axioms mass
#print axioms products
#print axioms split
end FractionalDual.Query.Product
