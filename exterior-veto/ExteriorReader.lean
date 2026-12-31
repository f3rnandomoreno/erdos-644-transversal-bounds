import ExteriorScale
import RankSharp

open Finset Cobertura
namespace ExteriorPressure
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
    {A W G Y : Finset α} {T t k e p n a b : ℕ}

/-- Soft support bound for any family satisfying P7. The support may
miss p points of the chosen anchor and e points of any row. -/
theorem soft (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (esc : ∀ F ∈ H, (F \ Y).card ≤ e) (ny : Y.card ≤ n)
    (ha : A ∈ H) (ap : (A \ Y).card ≤ p) :
    11 * T ≤ max (3 * k + 3 * n + 2 * p + 9 * e) (k + 4 * n + 3 * p + 8 * e) + 2 := by
  have tk := RankSharp.rank hp hr un
  by_cases ek : e < k
  · have length := size hr un esc ny ek
    have := budgets hp hr un tk (Set.Subset.refl H) hr (by omega) le_rfl esc ny ha ap
      (h := 1) (by omega)
    omega
  · omega

/-- On at most 2k points this gives 11*T ≤ 3*(k+n) except at
the complete-layer boundary where a two-unit allowance is necessary. -/
theorem dense (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (inside : ∀ F ∈ H, F ⊆ Y) (ny : Y.card ≤ n) (nk : n ≤ 2 * k) :
    11 * T ≤ 3 * (k + n) + 2 ∧
    (k + T < n → 11 * T ≤ 3 * (k + n)) := by
  obtain ⟨A, ha, _⟩ := hr ∅ (by simp)
  have esc : ∀ F ∈ H, (F \ Y).card ≤ 0 := by
    intro F hf
    rw [sdiff_eq_empty_iff_subset.mpr (inside F hf), card_empty]
  have tk := RankSharp.rank hp hr un
  refine ⟨by have := soft hp hr un esc ny ha (esc A ha); omega, ?_⟩
  intro spacing
  have := budgets hp hr un tk (Set.Subset.refl H) hr (by omega) le_rfl esc ny ha (esc A ha)
    (h := 0) (by omega)
  omega

/-- In particular, support at most 2k gives the coefficient 9/11. -/
theorem twice (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (inside : ∀ F ∈ H, F ⊆ Y) (ny : Y.card ≤ 2 * k) (large : 2 ≤ k) :
    11 * T ≤ 9 * k := by
  have bounds := dense hp hr un inside ny le_rfl
  omega

/-- At the previously studied support size 15k/8. -/
theorem narrow (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (inside : ∀ F ∈ H, F ⊆ Y) (ny : 8 * Y.card ≤ 15 * k) :
    88 * T ≤ 69 * k + 16 := by
  have bounds := dense hp hr un inside (n := Y.card) le_rfl (by omega)
  omega

/-- A residual family avoiding r prescribed points keeps budget T-r. -/
theorem residual (hr : Resiste H (T + 1)) {Z : Finset α} {r : ℕ}
    (zr : Z.card ≤ r) (rt : r ≤ T) :
    Resiste {F | F ∈ H ∧ Disjoint F Z} (T - r + 1) := by
  intro B cb
  have := card_union_le Z B
  obtain ⟨F, hf, d⟩ := hr (Z ∪ B) (by omega)
  obtain ⟨fz, fb⟩ := disjoint_union_right.mp d
  exact ⟨F, ⟨hf, fz⟩, fb⟩

/-- Universal escape test. Every veto of size r has a reply with more
than e exterior points. Only its three auxiliary rows pay the reduction
r in the veto budget. The last four still have budget T. -/
theorem escape (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (ny : Y.card ≤ n) (ha : A ∈ H) (ap : (A \ Y).card ≤ p)
    {r : ℕ} (rt : r ≤ T) (room : T + r ≤ k) (space : k + T < n + 2 * e + r)
    (first : 3 * k + 3 * n + 2 * p + 9 * e + 3 * r < 11 * T)
    (second : k + 4 * n + 3 * p + 8 * e + 5 * r ≤ 11 * T) :
    Resiste {F | F ∈ H ∧ e < (F \ Y).card} (r + 1) := by
  intro Z hz
  let K := {F | F ∈ H ∧ Disjoint F Z}
  have sub : K ⊆ H := fun _ h => h.1
  have ht : Resiste K (T - r + 1) := residual hr (by omega) rt
  by_contra no
  have esc : ∀ F ∈ K, (F \ Y).card ≤ e := by
    intro F hf
    exact le_of_not_gt (fun h => no ⟨F, ⟨hf.1, h⟩, hf.2⟩)
  have := budgets hp hr un (by omega) sub ht (by omega) (by omega) esc ny ha ap
    (h := 0) (by omega)
  omega

#print axioms soft
#print axioms dense
#print axioms twice
#print axioms narrow
#print axioms escape
end ExteriorPressure
