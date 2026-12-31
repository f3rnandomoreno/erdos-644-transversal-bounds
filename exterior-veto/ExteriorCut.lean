import ExteriorTrace

open Finset Cobertura
namespace ExteriorPressure
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
    {A W G Y : Finset α} {T t k e p n a b : ℕ}

set_option maxHeartbeats 900000 in
/-- The first block leaves k-p-a points. This is the symmetric choice
of the centred dump in the erdos644 project, now with unequal allowances
p ≤ e, different budgets, and two generally unequal final blocks. -/
theorem offset (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (tk : T ≤ k) (sub : K ⊆ H) (ht : Resiste K (t + 1))
    (small : t ≤ T) (esc : ∀ F ∈ K, (F \ Y).card ≤ e) (ny : Y.card ≤ n)
    (ha : A ∈ H) (ap : (A \ Y).card ≤ p) (pe : p ≤ e)
    {h : ℕ} (unit : h ≤ 1) (near : 2 * T ≤ n + e + h)
    (length : k + t ≤ n) (spacing : k + t < n + e + h) :
    8 * T + 3 * t ≤ 3 * k + 3 * n + p + 8 * e + 2 * h ∨
    2 * T + 3 * t < 2 * n + 3 * e + h := by
  by_contra! no
  obtain ⟨first, second⟩ := no
  have uk : ∀ F ∈ K, F.card = k := fun F f => un F (sub f)
  let R := traces K Y (k - e)
  have rt : Resiste R (t + 1) := project ht uk esc
  have ur : ∀ F ∈ R, F.card = k - e := fun _ f => f.2.1
  have er : ∀ F ∈ R, (F \ Y).card ≤ 0 := by
    intro F hf
    rw [sdiff_eq_empty_iff_subset.mpr hf.1, card_empty]
  obtain ⟨U, uy, cu, ua⟩ := truncate (un A ha) ap
  have up : (U \ Y).card ≤ 0 := by rw [sdiff_eq_empty_iff_subset.mpr uy, card_empty]
  let a := 2 * T + t - (n + p + 2 * e + h)
  let b := 2 * T + t - (n + 3 * e + h)
  have ca : a + n + p + 2 * e + h = 2 * T + t := by unfold a; omega
  have cb : b + n + 3 * e + h = 2 * T + t := by unfold b; omega
  have bounds : a ≤ t ∧ b ≤ t ∧ a ≤ k - p ∧ b ≤ k - e := by omega
  obtain ⟨W, hw, wa, fillW⟩ := one rt ur er ny cu up (a := (k - p) - a) (by omega) (by omega)
  have fits : a + (U ∩ W).card ≤ k - p ∧ b + (U ∩ W).card ≤ k - e ∧
      (k - p) + (k - e) ≤ t + (U ∩ W).card + a + b := by omega
  obtain ⟨G, hg, ga, gw, total⟩ := two rt ur er ny cu up hw fits.1 fits.2.1 fits.2.2
  have upperA := lift_gap hp hr un sub ht esc ny ha uy cu ua hg near spacing (by omega)
  obtain ⟨wy, cw, D, hd, wd⟩ := hw
  have upperW := lift_gap hp hr un sub ht esc ny (sub hd) wy cw wd hg near spacing (by omega)
  omega

#print axioms offset
end ExteriorPressure
