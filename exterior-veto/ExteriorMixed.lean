import ExteriorTrace
import RankSharp

/-!
Sharp contact test for a positive exterior allowance. The interval
argument of SharedTrace is applied to an outer anchor of a different
length. Strictness avoids the terminal common veto when e is positive.
-/
open Finset Cobertura
namespace ExteriorPressure
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
    {A W G Y : Finset α} {T t k e p n a b c : ℕ}

theorem strict_lift (positive : 0 < e) (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (sub : K ⊆ H) (ht : Resiste K (t + 1)) (esc : ∀ F ∈ K, (F \ Y).card ≤ e)
    (ny : Y.card ≤ n) {U V : Finset α} (ha : A ∈ H)
    (uy : U ⊆ Y) (cu : U.card = k - p) (ua : U ⊆ A)
    (hv : V ∈ traces K Y (k - e)) {h : ℕ} (near : 2 * T ≤ n + e + h)
    (spacing : k + t < n + e + h)
    (cut : n + p + 2 * e + h + (U ∩ V).card ≤ 2 * T + t) :
    2 * T + (U ∩ V).card < 2 * k + e := by
  obtain ⟨vy, cv, G, hg, vg⟩ := hv
  have contained : U ∪ V ⊆ (A ∪ G) ∩ Y :=
    subset_inter (union_subset_union ua vg) (union_subset uy vy)
  have incl := card_le_card contained
  have q := card_union_add_card_inter U V
  have w := card_union_add_card_inter A G
  rw [un _ ha, un _ (sub hg)] at w
  have full := card_union_add_card_inter (A ∪ G) Y
  have small := card_le_card (inter_subset_left (s₁ := A ∪ G) (s₂ := Y))
  have large := card_le_card (inter_subset_inter ua vg)
  have cost : (A ∩ G).card ≤ t := by omega
  by_contra! no
  obtain ⟨F, hf, dis, cap⟩ := fill ht esc (A ∪ G) (A ∩ G) cost
  have wide := StrictTriple.interior hp hr un ha (sub hg) (sub hf) dis (by omega) (by omega)
  omega

set_option maxHeartbeats 1200000 in
/-- Under a positive allowance, both the length restriction on
the veto and two units of rounding loss can be removed. -/
theorem mixed (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (sub : K ⊆ H) (ht : Resiste K (t + 1))
    (near : 2 * T ≤ k + t + c + e) (room : 2 * T ≤ k + t + 2 * e)
    (esc : ∀ F ∈ K, (F \ Y).card ≤ e) (ny : Y.card ≤ k + t + c)
    (ha : A ∈ H) (ap : (A \ Y).card ≤ p) (pe : p ≤ e) (positive : 0 < e) :
    8 * T + 2 ≤ 6 * k + 3 * c + p + 8 * e := by
  have tk := RankSharp.rank hp hr un
  by_contra! h
  let R := traces K Y (k - e)
  have rt : Resiste R (t + 1) := project ht (fun F f => un F (sub f)) esc
  have ur : ∀ F ∈ R, F.card = k - e := fun _ f => f.2.1
  have er : ∀ F ∈ R, (F \ Y).card ≤ 0 := by
    intro F hf
    rw [sdiff_eq_empty_iff_subset.mpr hf.1, card_empty]
  obtain ⟨U, uy, cu, ua⟩ := truncate (un A ha) ap
  have up : (U \ Y).card ≤ 0 := by rw [sdiff_eq_empty_iff_subset.mpr uy, card_empty]
  let a := 2 * T - (k + c + p + 2 * e)
  let b := 2 * T - (k + c + 3 * e)
  have ca : a + k + c + p + 2 * e = 2 * T := by unfold a; omega
  have cb : b + k + c + 3 * e = 2 * T := by unfold b; omega
  have bounds : a ≤ t ∧ b ≤ t ∧ a ≤ k - p ∧ b ≤ k - e := by omega
  obtain ⟨W, hw, wa, fillW⟩ := one rt ur er ny cu up (a := (k - p) - a) (by omega) (by omega)
  have jump : a < (U ∩ W).card := by
    by_contra! low
    have := strict_lift positive hp hr un sub ht esc ny ha uy cu ua hw
      (h := 0) (by omega) (by omega) (by omega)
    omega
  have fits : a + (U ∩ W).card ≤ k - p ∧ b + (U ∩ W).card ≤ k - e ∧
      (k - p) + (k - e) ≤ t + (U ∩ W).card + a + b := by omega
  obtain ⟨G, hg, ga, gw, total⟩ := two rt ur er ny cu up hw fits.1 fits.2.1 fits.2.2
  have upperA := strict_lift positive hp hr un sub ht esc ny ha uy cu ua hg
    (h := 0) (by omega) (by omega) (by omega)
  obtain ⟨wy, cw, D, hd, wd⟩ := hw
  have upperW := strict_lift positive hp hr un sub ht esc ny (sub hd) wy cw wd hg
    (h := 0) (by omega) (by omega) (by omega)
  omega

#print axioms strict_lift
#print axioms mixed
end ExteriorPressure
