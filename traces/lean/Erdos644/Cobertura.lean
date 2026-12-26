import Erdos644.Defs

set_option linter.unusedSectionVars false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

/-- Reparto en `m` piezas de capacidad `c` (la unión de las piezas cubre `s`). -/
theorem split_cover (m c : ℕ) : ∀ (s : Finset V), s.card ≤ m * c →
    ∃ A : Fin m → Finset V, (∀ i, (A i).card ≤ c) ∧ ∀ x ∈ s, ∃ i, x ∈ A i := by
  induction m with
  | zero =>
    intro s h
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun x hx => ?_⟩
    have : s.card = 0 := by simpa using h
    rw [Finset.card_eq_zero] at this
    simp [this] at hx
  | succ m ih =>
    intro s h
    by_cases hc : s.card ≤ c
    · exact ⟨fun _ => s, fun _ => hc, fun x hx => ⟨0, hx⟩⟩
    · obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (show c ≤ s.card by omega)
      have hs' : (s \ t).card ≤ m * c := by
        rw [Finset.card_sdiff_of_subset ht, htc]
        have : (m + 1) * c = m * c + c := by ring
        omega
      obtain ⟨A', hA', hcov⟩ := ih (s \ t) hs'
      refine ⟨Fin.cons t A', ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using htc.le
        · simpa using hA' j
      · intro x hx
        by_cases hxt : x ∈ t
        · exact ⟨0, by simpa using hxt⟩
        · obtain ⟨j, hj⟩ := hcov x (Finset.mem_sdiff.mpr ⟨hx, hxt⟩)
          exact ⟨j.succ, by simpa using hj⟩

/-- Un conjunto de tamaño ≤ 2 es vacío, `{a}` o `{a, b}`. -/
theorem exists_pair_cover {X : Finset V} (hX : X.card ≤ 2) :
    X = ∅ ∨ (∃ a, X = {a}) ∨ ∃ a b, X = {a, b} := by
  have : X.card = 0 ∨ X.card = 1 ∨ X.card = 2 := by omega
  rcases this with h | h | h
  · left; exact Finset.card_eq_zero.mp h
  · right; left; exact Finset.card_eq_one.mp h
  · right; right
    obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h
    exact ⟨a, b, hab⟩

end Erdos644
