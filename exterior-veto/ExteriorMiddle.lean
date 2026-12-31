import ExteriorCut
import RankSharp
/-!
The uniform support calculation and a separate interface to prescribed
intersections. The latter is conditional on the existence of the two
traces, so no combinatorial projection theorem is imported or assumed
as a global declaration.
-/
open Finset Cobertura
namespace ExteriorPressure
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
    {A W G Y : Finset α} {T t k e p n c : ℕ}

theorem broad (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (esc : ∀ F ∈ H, (F \ Y).card ≤ e) (ny : Y.card ≤ n)
    (ha : A ∈ H) (ap : (A \ Y).card ≤ p) (pe : p ≤ e)
    (length : k + T ≤ n) (limit : 7 * n ≤ 15 * k + 11) :
    11 * T ≤ 3 * (k + n) + p + 8 * e + 2 ∧
      (3 * k + 2 ≤ 4 * T → 11 * T ≤ 3 * (k + n) + p + 8 * e) := by
  have tk := RankSharp.rank hp hr un
  by_cases space : k + T < n + e
  · have := offset hp hr un tk (Set.Subset.refl H) hr le_rfl esc ny ha ap pe
      (h := 0) (by omega) (by omega) length (by omega)
    omega
  · have := offset hp hr un tk (Set.Subset.refl H) hr le_rfl esc ny ha ap pe
      (h := 1) (by omega) (by omega) length (by omega)
    omega

/-- At the projected middle, the support excess costs one per point
instead of three halves in the bound on 4T-3k. -/
theorem middle (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (sub : K ⊆ H) (ht : Resiste K (t + 1))
    (esc : ∀ F ∈ K, (F \ Y).card ≤ e) (ny : Y.card ≤ k + t + c)
    (near : 2 * T ≤ k + t + c)
    (pair : ∃ U ∈ traces K Y (k - e), ∃ V ∈ traces K Y (k - e),
      (U ∩ V).card = (k - (c + 2 * e)) / 2) :
    4 * T ≤ 3 * k + c + 4 * e + 1 := by
  have tk := RankSharp.rank hp hr un
  obtain ⟨U, ⟨uy, cu, A, ha, ua⟩, V, hv, eq⟩ := pair
  by_contra! h
  by_cases space : c + e = 0
  · have := lift_gap hp hr un sub ht esc ny (sub ha) uy cu ua hv
      (h := 1) (by omega) (by omega) (by omega)
    omega
  · have := lift_gap hp hr un sub ht esc ny (sub ha) uy cu ua hv
      (h := 0) (by omega) (by omega) (by omega)
    omega

/-- Conditional use of the prescribed-intersection criterion of
López Sanz and OpenAI Codex. The premise states exactly the pair
needed from that paper for this particular projected family. -/
theorem transfer (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (sub : K ⊆ H) (ht : Resiste K (t + 1))
    (esc : ∀ F ∈ K, (F \ Y).card ≤ e) (ny : Y.card ≤ k + t + c)
    (near : 2 * T ≤ k + t + c)
    (criterion : 3 * k + c + 2 ≤ 4 * t + 2 * e →
       ∃ U ∈ traces K Y (k - e), ∃ V ∈ traces K Y (k - e),
         (U ∩ V).card = (k - (c + 2 * e)) / 2) :
    4 * T ≤ 3 * k + c + 4 * e + 1 ∨ 4 * t + 2 * e ≤ 3 * k + c + 1 := by
  by_cases limit : 3 * k + c + 2 ≤ 4 * t + 2 * e
  · exact .inl (middle hp hr un sub ht esc ny near (criterion limit))
  exact .inr (by omega)

#print axioms broad
#print axioms middle
#print axioms transfer
end ExteriorPressure
