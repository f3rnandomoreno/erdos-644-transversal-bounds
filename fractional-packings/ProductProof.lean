import ProductSplit

/-!
Second product inequality and full discharge of ProductInput. The rank
hypothesis is the upper bound 4m. Neither finiteness of the ambient set
nor uniformity nor strict positivity of m is used.
-/
namespace FractionalDual.Query
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B D E F : Finset α} {m : ℕ}

namespace Product
set_option maxHeartbeats 650000 in
theorem fixed (hp : P7 H) (hr : Resiste H (3*m+1))
    (size : ∀ F ∈ H, F.card ≤ 4*m)
    (a : A ∈ H) (b : B ∈ H) (d : D ∈ H) (e : E ∈ H)
    (ak : Disjoint A (common B D E)) (km : (common B D E).card ≤ m)
    (limit : productCost A B D E + (B ∩ D).card ≤ 3*m + (common B D E).card) :
    2*m + (onlyOne A E B D).card < (common B D E).card + 2 * productCost A B D E := by
  by_contra! h
  have pay := paid A B D E
  obtain ⟨F, f, L⟩ := prepare hr size a ak (by unfold productCost at *; omega)
  have excess := overflow hp hr a b d e f L km
  have base := (charges ak).1
  have full := leftSize A F
  have rank := L.rank
  let T := F \ A
  let J := T ∩ (B ∩ D)
  let W := touch A B D E
  let S := W \ onlyOne A E B D
  have sw : onlyOne A E B D ⊆ W := sdiff_subset.trans subset_union_right
  have cs : S.card + (onlyOne A E B D).card = W.card := card_sdiff_add_card_eq_card sw
  have jk : J ⊆ (B ∩ D) \ common B D E := by
    intro x hx
    obtain ⟨t,bd⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨bd, disjoint_left.mp L.fk (mem_sdiff.mp t).1⟩
  have cj := card_le_card jk
  rw [card_sdiff_of_subset (show common B D E ⊆ B ∩ D from inter_subset_left)] at cj
  have ck := card_le_card (show common B D E ⊆ B ∩ D from inter_subset_left)
  have jt : J ⊆ T := inter_subset_left
  have rest := card_sdiff_add_card_eq_card jt
  change 3*m < W.card + T.card at excess
  change W.card + (twice A B D E).card = productCost A B D E at base
  change (A ∩ F).card + T.card = F.card at full
  let u := 3*m - ((common B D E).card + (A ∩ F).card + S.card)
  have cu : u + (common B D E).card + (A ∩ F).card + S.card = 3*m := by unfold u; omega
  obtain ⟨U, us, len⟩ := exists_subset_card_eq (s := T \ J)
    (n := min u (T \ J).card) (min_le_right ..)
  let V := (T \ J) \ U
  have cv : W.card + J.card + V.card ≤ 3*m := by
    unfold V
    rw [card_sdiff_of_subset us]
    omega
  refine barrier hp hr a b d e f L (X := S ∪ U) (Y := W ∪ J ∪ V)
    (by have := card_union_le S U; omega) ((tresCard ..).trans cv) ?_
  intro x hx y hy hb hd _
  by_cases yj : y ∈ J
  · exact .inr ⟨mem_union_left _ (mem_union_left _ hx), mem_union_left _ (mem_union_right _ yj)⟩
  by_cases yu : y ∈ U
  · have xs : x ∈ S := by
      refine mem_sdiff.mpr ⟨hx, ?_⟩
      intro one
      have ex := (mem_sdiff.mp one).2
      exact yj (mem_inter.mpr ⟨hy, mem_inter.mpr
        ⟨hb.resolve_left (fun h => ex (mem_union_left _ h)),
          hd.resolve_left (fun h => ex (mem_union_right _ h))⟩⟩)
    exact .inl ⟨mem_union_left _ xs, mem_union_right _ yu⟩
  exact .inr ⟨mem_union_left _ (mem_union_left _ hx),
    mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy,yj⟩,yu⟩)⟩
end Product

/-- The two inequalities from Section 2 of energy.tex imply exactly
the product interface needed by DualLow.low. -/
theorem productInput (hp : P7 H) (hr : Resiste H (3*m+1))
    (size : ∀ F ∈ H, F.card ≤ 4*m) : ProductInput H m := by
  intro A a B b D d E e ak km
  have first := Product.split hp hr size a b d e ak km
  have pay := Product.paid A B D E
  unfold Product.common at first
  refine ⟨productCost A B D E - Product.largest A B D E, by omega, ?_⟩
  intro pin limit
  have second := Product.fixed hp hr size a b d e ak km limit
  unfold Product.common at second
  unfold Product.largest at *
  omega

#print axioms Product.fixed
#print axioms productInput
end FractionalDual.Query
