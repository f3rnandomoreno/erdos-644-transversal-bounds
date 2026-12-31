import ExteriorTest

open Finset Cobertura
namespace ExteriorPressure
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
    {A W G Y : Finset α} {T t k e p n a b : ℕ}

/-- A support cannot be shorter than the residual veto plus the
part of a row that must remain inside. -/
theorem size (ht : Resiste K (t + 1)) (un : ∀ F ∈ K, F.card = k)
    (esc : ∀ F ∈ K, (F \ Y).card ≤ e) (ny : Y.card ≤ n) (ek : e < k) :
    k + t ≤ n + e := by
  obtain ⟨F, hf, _, bound⟩ := fill ht esc ∅ ∅ (by simp)
  simp only [empty_union, card_empty, zero_add, add_zero, un F hf] at bound
  omega

set_option maxHeartbeats 900000 in
/-- Two potentially different budgets. The outer anchor need not
belong to the resistant subfamily. In the applications h is zero except
when k+t=n and e=0, where a unit keeps the contacts strictly interior. -/
theorem budgets (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (tk : T ≤ k) (sub : K ⊆ H) (ht : Resiste K (t + 1))
    (near : 2 * T ≤ k + t) (small : t ≤ T)
    (esc : ∀ F ∈ K, (F \ Y).card ≤ e) (ny : Y.card ≤ n)
    (ha : A ∈ H) (ap : (A \ Y).card ≤ p) {h : ℕ} (spacing : k + t < n + 2 * e + h) :
    8 * T + 3 * t ≤ 3 * k + 3 * n + 2 * p + 9 * e + 2 * h ∨
    6 * T + 5 * t < k + 4 * n + 3 * p + 8 * e + 3 * h := by
  by_contra! no
  obtain ⟨first, second⟩ := no
  have uk : ∀ F ∈ K, F.card = k := fun F f => un F (sub f)
  have length := size ht uk esc ny (by omega)
  let a := 2 * T + t - (n + p + 2 * e + h)
  let b := 2 * T + t - (n + 3 * e + h)
  have ca : a + n + p + 2 * e + h = 2 * T + t := by unfold a; omega
  have cb : b + n + 3 * e + h = 2 * T + t := by unfold b; omega
  have bounds : k ≤ t + a ∧ a ≤ t ∧ b ≤ t ∧ k + a < 2 * T ∧ k + b < 2 * T := by
    omega
  have limitA (F : Finset α) (hf : F ∈ K) (smallA : (A ∩ F).card ≤ a) :
      2 * T + (A ∩ F).card ≤ 2 * k + e :=
    gap hp hr un sub ht esc ny ha ap hf (by omega) (by omega) (by omega)
  obtain ⟨W, hw, wa, fillW⟩ := one ht uk esc ny (un A ha) ap (a := a) (by omega) bounds.1
  have upper := limitA W hw wa
  have occupied : k + t + a ≤ n + p + e + (A ∩ W).card := by omega
  have fits : a + (A ∩ W).card ≤ k ∧ b + (A ∩ W).card ≤ k ∧
      k + k ≤ t + (A ∩ W).card + a + b := by omega
  obtain ⟨G, hg, ga, gw, total⟩ := two ht uk esc ny (un A ha) ap hw fits.1 fits.2.1 fits.2.2
  have upperA := limitA G hg ga
  have upperW := gap hp hr un sub ht esc ny (sub hw) (esc W hw) hg
    (by omega) (by omega) (by omega)
  omega

#print axioms budgets
end ExteriorPressure
