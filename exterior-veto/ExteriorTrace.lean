import ExteriorTest

/-!
Projected rows of different lengths. The geometry of the original
two rows is retained through the cardinality of their union.
-/
open Finset Cobertura
namespace ExteriorPressure
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
    {A W G Y : Finset α} {T t k e p n a b : ℕ}

def traces (K : Set (Finset α)) (Y : Finset α) (l : ℕ) : Set (Finset α) :=
  {U | U ⊆ Y ∧ U.card = l ∧ ∃ F ∈ K, U ⊆ F}

theorem truncate (ka : A.card = k) (ap : (A \ Y).card ≤ p) :
    ∃ U ⊆ Y, U.card = k - p ∧ U ⊆ A := by
  have := card_sdiff_add_card_inter A Y
  obtain ⟨U, sub, eq⟩ := exists_subset_card_eq (s := A ∩ Y) (n := k - p) (by omega)
  exact ⟨U, sub.trans inter_subset_right, eq, sub.trans inter_subset_left⟩

theorem project (ht : Resiste K (t + 1)) (un : ∀ F ∈ K, F.card = k)
    (esc : ∀ F ∈ K, (F \ Y).card ≤ e) :
    Resiste (traces K Y (k - e)) (t + 1) := by
  intro Z hz
  obtain ⟨F, hf, dis⟩ := ht Z hz
  obtain ⟨V, vy, cv, vf⟩ := truncate (un F hf) (esc F hf)
  exact ⟨V, ⟨vy, cv, F, hf, vf⟩, dis.mono_left vf⟩

/-- A projected intersection can be tested using the full original pair.
The exterior and the discarded internal points are charged only once. -/
theorem lift_gap (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (sub : K ⊆ H) (ht : Resiste K (t + 1)) (esc : ∀ F ∈ K, (F \ Y).card ≤ e)
    (ny : Y.card ≤ n) {U V : Finset α} (ha : A ∈ H)
    (uy : U ⊆ Y) (cu : U.card = k - p) (ua : U ⊆ A)
    (hv : V ∈ traces K Y (k - e)) {h : ℕ} (near : 2 * T ≤ n + e + h)
    (spacing : k + t < n + e + h)
    (cut : n + p + 2 * e + h + (U ∩ V).card ≤ 2 * T + t) :
    2 * T + (U ∩ V).card ≤ 2 * k + e := by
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

#print axioms project
#print axioms lift_gap
end ExteriorPressure
