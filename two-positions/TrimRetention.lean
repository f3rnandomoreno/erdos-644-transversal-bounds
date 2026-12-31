import TrimArea

/-!
Two prescribed positions survive even above the load threshold where
the old list can contain a base row. This is a sufficient bound only.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {R : Lista α} {Z : Finset α} {L : Finset (Finset α)}

private theorem no_area {F : Finset α} (f : F ∈ M.family) (nb : ¬ M.Base F) :
    M.rect F = ∅ := by
  rcases f with rfl|rfl|b
  · rw [rect,sdiff_eq_empty_iff_subset.mpr (show M.X ⊆ M.A from subset_union_left)]
    simp
  · rw [rect,sdiff_eq_empty_iff_subset.mpr (show M.Y ⊆ M.B from subset_union_left)]
    simp
  exact (nb b).elim

theorem two_areas (rows : ∀ i, R i ∈ M.family) (few : load R < 8*m)
    (threshold : 40*m*load R < load R*load R+160*m*m) (i j : Idx) :
    (M.rect (R i) ∪ M.rect (R j)).card < m*m := by
  by_cases a : M.Base (R i)
  · by_cases b : M.Base (R j)
    · have eq : i=j := by
        by_contra ne
        exact (not_lt_of_ge (M.two_base rows ne a b)) few
      rw [← eq,union_idempotent]
      exact M.light_area rows few threshold a
    rw [M.no_area (rows j) b,union_empty]
    exact M.light_area rows few threshold a
  rw [M.no_area (rows i) a,empty_union]
  by_cases b : M.Base (R j)
  · exact M.light_area rows few threshold b
  rw [M.no_area (rows j) b,card_empty]
  exact Nat.mul_pos M.pos M.pos

theorem retain_margin (rows : ∀ i, R i ∈ M.family) (few : load R < 8*m)
    (threshold : 40*m*load R < load R*load R+160*m*m) (i j : Idx)
    (sub : (L : Set (Finset α)) ⊆ M.family) (small : L.card≤5) :
    Covered (insert (R i) (insert (R j) L)) := by
  by_contra no
  let V := M.rect (R i) ∪ M.rect (R j)
  have miss : M.X ×ˢ M.Y ⊆ V ∪ L.biUnion M.rect := by
    rintro ⟨x,y⟩ h
    obtain ⟨xx,yy⟩ := mem_product.mp h
    have deny : ¬ ∀ F ∈ insert (R i) (insert (R j) L), x ∈ F ∨ y ∈ F :=
      fun c => no ⟨x,y,c⟩
    push Not at deny
    obtain ⟨F,f,nx,ny⟩ := deny
    have p : (x,y) ∈ M.rect F := mem_product.mpr
      ⟨mem_sdiff.mpr ⟨xx,nx⟩,mem_sdiff.mpr ⟨yy,ny⟩⟩
    simp only [mem_insert] at f
    rcases f with rfl|rfl|q
    · exact mem_union_left _ (mem_union_left _ p)
    · exact mem_union_left _ (mem_union_right _ p)
    exact mem_union_right _ (mem_biUnion.mpr ⟨F,q,p⟩)
  have lower := (card_le_card miss).trans (card_union_le _ _)
  rw [card_product,M.cx,M.cy] at lower
  have rest := sum_le_card_nsmul L (fun F => (M.rect F).card) (16*m*m)
    (fun _ f => M.area_cap (sub f))
  rw [Nat.nsmul_eq_mul] at rest
  have upper := card_biUnion_le.trans (rest.trans (Nat.mul_le_mul_right _ small))
  have reserve : V.card < m*m := M.two_areas rows few threshold i j
  nlinarith only [lower,upper,reserve]

private theorem easy {p : ℕ} (pos : 0 < m) (small : 2*p≤9*m) :
    40*m*p < p*p+160*m*m := by
  nlinarith [sq_nonneg ((2:ℤ)*p-9*m),Nat.mul_le_mul_right m small,Nat.mul_pos pos pos]

theorem trim_retention (rows : ∀ i, R i ∈ M.trim Z) (low : 2*load R ≤ 9*m)
    (i j : Idx) (sub : (L : Set (Finset α)) ⊆ M.trim Z) (small : L.card≤5) :
    Covered (insert (R i) (insert (R j) L)) := by
  have p := M.pos
  have h := easy p low
  exact M.retain_margin (R:=R) (fun i => (rows i).1) (by omega) h i j
    (fun _ q => (sub q).1) small

#print axioms two_areas
#print axioms retain_margin
#print axioms trim_retention
end PairBarrier.Data
