import ExteriorWitness
/-!
Every transversal hitting the rows with a prescribed exterior size
pays for its location. No condition on the six-row minimum is imposed.
-/
open Finset Cobertura
namespace ExteriorPressure
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {A W G Y Z : Finset α} {T k e c : ℕ}

/-- A veto point in the anchor costs one, one outside the support
costs three, and other veto points cost zero in the second alternative. -/
theorem toll (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (ny : Y.card ≤ k + T + c)
    (ha : A ∈ H) (ay : A ⊆ Y)
    (cover : ∀ F ∈ H, e < (F \ Y).card → ¬ Disjoint F Z) :
    2 * k + 2 < 2 * Z.card + (Z \ Y).card + c + 2 * T ∨
    8 * T ≤ 6 * k + 3 * c + 3 * (Z \ Y).card + min (A ∩ Z).card e + 8 * e := by
  by_cases cost : 2 * Z.card + (Z \ Y).card + c + 2 * T ≤ 2 * k + 2
  · obtain ⟨G, hg, dis, all⟩ := witness hp hr un margin ny cost
    have low := le_of_not_gt (fun h => cover G hg h dis)
    have incl : A \ (Y \ Z) ⊆ A ∩ Z := by
      intro x hx
      obtain ⟨a, nx⟩ := mem_sdiff.mp hx
      exact mem_inter.mpr ⟨a, by
        by_contra xz
        exact nx (mem_sdiff.mpr ⟨ay a, xz⟩)⟩
    have := card_le_card incl
    have bill := all A ha
    exact .inr (by omega)
  exact .inl (by omega)

/-- For every near support, the escaping rows themselves contain
a subfamily of linear transversal number under a linear violation of 3/4. -/
theorem counterexample (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (margin : 3 * k + 2 ≤ 4 * T)
    (range : 6 * T ≤ 5 * k + 2) (ny : Y.card ≤ k + T + c)
    (gap : 6 * k + 3 * c < 8 * T) :
    Resiste {F | F ∈ H ∧ 8 * T ≤ 6 * k + 3 * c + 18 * (F \ Y).card}
      ((8 * T - (6 * k + 3 * c)) / 6 + 1) := by
  intro Z hz
  have count := card_sdiff_add_card_inter Z Y
  obtain ⟨G, hg, dis, wide⟩ := witness_free hp hr un margin ny (Z := Z) (by omega)
  exact ⟨G, ⟨hg, by omega⟩, dis⟩

/-- If the support contains a row the width coefficient improves to 16. -/
theorem anchored_counterexample (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (margin : 3 * k + 2 ≤ 4 * T)
    (range : 6 * T ≤ 5 * k + 2) (ny : Y.card ≤ k + T + c)
    (gap : 6 * k + 3 * c < 8 * T) (ha : A ∈ H) (ay : A ⊆ Y) :
    Resiste {F | F ∈ H ∧ 8 * T ≤ 6 * k + 3 * c + 16 * (F \ Y).card}
      ((8 * T - (6 * k + 3 * c)) / 6 + 1) := by
  intro Z hz
  obtain ⟨F, ⟨hf, wide⟩, dis⟩ := resistant_escape hp hr un margin ny ha ay
    (r := (8 * T - (6 * k + 3 * c)) / 6) (by omega) Z hz
  exact ⟨F, ⟨hf, by omega⟩, dis⟩

/-- Distant pairs now have a single reply outside their union
that misses their intersection and pays for the smaller of two losses. -/
theorem pair_veto (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (ha : A ∈ H) (hw : W ∈ H) (far : (A ∩ W).card + T ≤ k)
    (margin : 3 * k + 2 ≤ 4 * T) :
    ∃ G ∈ H, Disjoint G (A ∩ W) ∧
      11 * T ≤ 3 * k + 3 * (A ∪ W).card + min (A ∩ W).card (G \ (A ∪ W)).card
        + 8 * (G \ (A ∪ W)).card := by
  have eq := card_union_add_card_inter A W
  rw [un _ ha, un _ hw] at eq
  have empty : ((A ∩ W) \ (A ∪ W)).card = 0 := by
    rw [sdiff_eq_empty_iff_subset.mpr (inter_subset_left.trans subset_union_left), card_empty]
  obtain ⟨G, hg, dis, all⟩ := witness hp hr un margin (Y := A ∪ W) (Z := A ∩ W)
    (c := k - T - (A ∩ W).card) (by omega) (by omega)
  have incl : A \ ((A ∪ W) \ (A ∩ W)) ⊆ A ∩ W := by
    intro x h
    obtain ⟨a, nx⟩ := mem_sdiff.mp h
    by_contra nw
    exact nx (mem_sdiff.mpr ⟨mem_union_left _ a, nw⟩)
  have := card_le_card incl
  have bill := all A ha
  exact ⟨G, hg, dis, by omega⟩

#print axioms toll
#print axioms counterexample
#print axioms anchored_counterexample
#print axioms pair_veto
end ExteriorPressure
