import Erdos644.Codex013

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

namespace TwoBlock

variable {k : ℕ} (M : TwoBlock V k)

/-- **Obtención de dos ajenas disjuntas** (Lema P + cota de la parte ajena). Dado `B₁ ∈ ℬ`,
hay `B₂ ∈ ℬ` con partes ajenas disjuntas, si `(B₁ ∩ X).card + (k+4)/5 < t`. -/
theorem second_foreign [Fintype V] (hk1 : 1 ≤ k) {a t : ℕ} (hτA : tau M.𝒜 = a)
    (hτ : tau (M.𝒜 ∪ M.ℬ) = t) (hP7 : P7 (M.𝒜 ∪ M.ℬ)) {B₁ : Finset V} (hB₁ : B₁ ∈ M.ℬ)
    (hsize : (B₁ ∩ M.X).card + (k + 4) / 5 < t) :
    ∃ B₂ ∈ M.ℬ, Disjoint (B₂ ∩ M.X) (B₁ ∩ M.X) := by
  set H := M.𝒜 ∪ M.ℬ with hH
  have hrank : RankLE H k := fun E hE => (M.unif E hE).le
  have hne : ∀ E ∈ H.filter (fun F => Disjoint F B₁), E.Nonempty := fun E hE => by
    have hEH := (Finset.mem_filter.mp hE).1
    apply Finset.card_pos.mp
    rw [M.unif E hEH]; omega
  obtain ⟨L, hL, hLcard⟩ := exists_min_transversal (H.filter (fun F => Disjoint F B₁)) hne
  have hLle : L.card ≤ (k + 4) / 5 := by
    rw [hLcard]; exact tau_disjoint_le H k hrank hP7 B₁ (Finset.mem_union_right _ hB₁)
  have hsz : ((B₁ ∩ M.X) ∪ L).card < tau H := by
    have := Finset.card_union_le (B₁ ∩ M.X) L
    omega
  obtain ⟨B₂, hB₂H, hB₂d⟩ := exists_reply (H := H) hsz
  rcases Finset.mem_union.mp hB₂H with hA | hB
  · -- `B₂ ∈ 𝒜` es imposible: estaría en `H^{B₁}` y `L` la cortaría
    exfalso
    have hmem : B₂ ∈ H.filter (fun F => Disjoint F B₁) := by
      rw [Finset.mem_filter]
      refine ⟨hB₂H, ?_⟩
      rw [Finset.disjoint_left]
      intro x hx2 hx1
      have hxX := M.A_sub B₂ hA hx2
      exact (Finset.disjoint_left.mp hB₂d) hx2 (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx1, hxX⟩))
    obtain ⟨x, hxL, hxB⟩ := hL B₂ hmem
    exact (Finset.disjoint_left.mp hB₂d) hxB (Finset.mem_union_right _ hxL)
  · refine ⟨B₂, hB, ?_⟩
    rw [Finset.disjoint_left]
    intro x hx2 hx1
    exact (Finset.disjoint_left.mp hB₂d) (Finset.mem_inter.mp hx2).1
      (Finset.mem_union_left _ hx1)

end TwoBlock

end Erdos644
