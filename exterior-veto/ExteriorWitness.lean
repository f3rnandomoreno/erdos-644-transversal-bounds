import ExteriorVeto
import ExteriorCut
import Mathlib.Data.Nat.Find

open Finset Cobertura
namespace ExteriorPressure
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
    {A W G Y : Finset α} {T t k e p n a b : ℕ}
variable {Z : Finset α} {c : ℕ}

private theorem maximum (un : ∀ F ∈ K, F.card = k) (t : ℕ)
    (ht : Resiste K (t + 1)) (Y : Finset α) :
    ∃ G ∈ K, ∀ F ∈ K, (F \ Y).card ≤ (G \ Y).card := by
  classical
  obtain ⟨A, ha, _⟩ := ht ∅ (by simp)
  let P := fun i : ℕ => ∃ F ∈ K, (F \ Y).card = i
  have cap (F : Finset α) (hf : F ∈ K) : (F \ Y).card ≤ k :=
    (card_le_card sdiff_subset).trans (un F hf).le
  obtain ⟨G, hg, eq⟩ := Nat.findGreatest_spec (P := P) (cap A ha) ⟨A, ha, rfl⟩
  refine ⟨G, hg, ?_⟩
  intro F hf
  rw [eq]
  exact Nat.le_findGreatest (P := P) (cap F hf) ⟨F, hf, rfl⟩

private theorem adjusted (Y : Finset α) (miss : Disjoint G Z) :
    G \ (Y \ Z) = G \ Y := by
  ext x
  by_cases g : x ∈ G
  · have nz : x ∉ Z := disjoint_left.mp miss g
    simp [g, nz]
  · simp [g]

set_option maxHeartbeats 900000 in
/-- One escaping row works simultaneously for every choice of outer anchor.
Vetoes inside the support cost nothing in the first alternative of budgets.
The loss charged on an anchor never exceeds the escape of the chosen row. -/
theorem witness (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (ny : Y.card ≤ k + T + c)
    (cost : 2 * Z.card + (Z \ Y).card + c + 2 * T ≤ 2 * k + 2) :
    ∃ G ∈ H, Disjoint G Z ∧ ∀ A ∈ H,
      8 * T ≤ 6 * k + 3 * c + 3 * (Z \ Y).card +
        min (A \ (Y \ Z)).card (G \ Y).card + 8 * (G \ Y).card := by
  have tk := RankSharp.rank hp hr un
  let K := {F | F ∈ H ∧ Disjoint F Z}
  have sub : K ⊆ H := fun _ h => h.1
  have ht : Resiste K (T - Z.card + 1) := residual hr le_rfl (by omega)
  obtain ⟨G, hg, bound⟩ := maximum (K := K) (k := k) (fun F f => un F (sub f)) _ ht Y
  let w := (G \ Y).card
  have esc : ∀ F ∈ K, (F \ (Y \ Z)).card ≤ w := by
    intro F hf
    rw [adjusted Y hf.2]
    exact bound F hf
  have f := card_sdiff_add_card_inter Y Z
  have g := card_sdiff_add_card_inter Z Y
  rw [inter_comm Z Y] at g
  let N := k + T + c - (Y ∩ Z).card
  have nc : N + (Y ∩ Z).card = k + T + c := by unfold N; omega
  have sy : (Y \ Z).card ≤ N := by omega
  refine ⟨G, hg.1, hg.2, ?_⟩
  intro A ha
  let p := min (A \ (Y \ Z)).card w
  have pe : p ≤ w := min_le_right _ _
  have ext : ∃ D ∈ H, (D \ (Y \ Z)).card ≤ p := by
    rcases le_total (A \ (Y \ Z)).card w with l | r
    · exact ⟨A, ha, by unfold p; rw [min_eq_left l]⟩
    · exact ⟨G, hg.1, by unfold p; rw [min_eq_right r]; exact esc G hg⟩
  obtain ⟨D, hd, dp⟩ := ext
  change 8 * T ≤ 6 * k + 3 * c + 3 * (Z \ Y).card + p + 8 * w
  by_cases spacing : k + (T - Z.card) < N + w
  · have := offset hp hr un tk sub ht (by omega) esc sy hd dp pe
      (h := 0) (by omega) (by omega) (by omega) (by omega)
    omega
  · have := offset hp hr un tk sub ht (by omega) esc sy hd dp pe
      (h := 1) (by omega) (by omega) (by omega) (by omega)
    omega

/-- A form in which the anchor disappears completely. -/
theorem witness_free (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (ny : Y.card ≤ k + T + c)
    (cost : 2 * Z.card + (Z \ Y).card + c + 2 * T ≤ 2 * k + 2) :
    ∃ G ∈ H, Disjoint G Z ∧
      8 * T ≤ 6 * k + 3 * c + 3 * (Z \ Y).card + 9 * (G \ Y).card := by
  obtain ⟨G, hg, gz, all⟩ := witness hp hr un margin ny cost
  exact ⟨G, hg, gz, by have := all G hg; omega⟩

/-- Any anchored support admits a large escape after an arbitrary veto.
The reply family has transversal number greater than r. -/
theorem resistant_escape (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (margin : 3 * k + 2 ≤ 4 * T)
    (ny : Y.card ≤ k + T + c) (ha : A ∈ H) (ay : A ⊆ Y)
    {r : ℕ} (cost : 3 * r + c + 2 * T ≤ 2 * k + 2) :
    Resiste {F | F ∈ H ∧ 8 * T ≤ 6 * k + 3 * c + 3 * r + 8 * (F \ Y).card}
      (r + 1) := by
  intro Z hz
  have card := card_sdiff_add_card_inter Z Y
  obtain ⟨G, hg, gz, all⟩ := witness hp hr un margin ny (Z := Z) (by omega)
  have incl : A \ (Y \ Z) ⊆ Z ∩ Y := by
    intro x h
    obtain ⟨xa, hx⟩ := mem_sdiff.mp h
    exact mem_inter.mpr ⟨by
      by_contra xz
      exact hx (mem_sdiff.mpr ⟨ay xa, xz⟩), ay xa⟩
  have count := card_le_card incl
  have := all A ha
  exact ⟨G, ⟨hg, by omega⟩, gz⟩

#print axioms witness
#print axioms witness_free
#print axioms resistant_escape
end ExteriorPressure
