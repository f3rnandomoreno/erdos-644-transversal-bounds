import Erdos644.Codex013a

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

/-- Modelo explícito de dos bloques. -/
structure TwoBlock (V : Type*) [DecidableEq V] (k : ℕ) where
  X : Finset V
  Y : Finset V
  𝒜 : Finset (Finset V)
  ℬ : Finset (Finset V)
  disj : Disjoint X Y
  A_sub : ∀ A ∈ 𝒜, A ⊆ X
  B_sub : ∀ B ∈ ℬ, B ⊆ X ∪ Y
  unif : IsUniform (𝒜 ∪ ℬ) k
  three : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, ∀ B₃ ∈ ℬ, (B₁ ∩ B₂ ∩ B₃ ∩ Y).Nonempty

namespace TwoBlock

variable {k : ℕ} (M : TwoBlock V k)

theorem B_card_split {B : Finset V} (hB : B ∈ M.ℬ) :
    (B ∩ M.X).card + (B ∩ M.Y).card = k := by
  have hk : B.card = k := M.unif B (Finset.mem_union_right _ hB)
  have hd : Disjoint (B ∩ M.X) (B ∩ M.Y) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right M.disj)
  have hu : (B ∩ M.X) ∪ (B ∩ M.Y) = B := by
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr (M.B_sub B hB)
  rw [← Finset.card_union_of_disjoint hd, hu, hk]

/-- Una transversal de las partes principales completada con una de `𝒜` es transversal de `H`. -/
theorem mainpart_transversal [Fintype V] (hk1 : 1 ≤ k) {a t : ℕ} (hτA : tau M.𝒜 = a)
    (hτ : tau (M.𝒜 ∪ M.ℬ) = t) (T : Finset V)
    (hT : ∀ B ∈ M.ℬ, ∃ x ∈ T, x ∈ B ∩ M.Y) : t ≤ T.card + a := by
  have hne : ∀ E ∈ M.𝒜, E.Nonempty := fun E hE => by
    apply Finset.card_pos.mp
    rw [M.unif E (Finset.mem_union_left _ hE)]; omega
  obtain ⟨TA, hTA, hcard⟩ := exists_min_transversal M.𝒜 hne
  have htr : IsTransversal (M.𝒜 ∪ M.ℬ) (T ∪ TA) := by
    intro E hE
    rcases Finset.mem_union.mp hE with h | h
    · obtain ⟨x, hx, hxE⟩ := hTA E h
      exact ⟨x, Finset.mem_union_right _ hx, hxE⟩
    · obtain ⟨x, hx, hxE⟩ := hT E h
      exact ⟨x, Finset.mem_union_left _ hx, (Finset.mem_inter.mp hxE).1⟩
  have h1 := tau_le_card htr
  have h2 := Finset.card_union_le T TA
  omega

/-- Parte ajena acotada: `|B ∩ X| + 2(t − a) ≤ k + 1`. -/
theorem foreign_bound [Fintype V] (hk1 : 1 ≤ k) {a t : ℕ} (hτA : tau M.𝒜 = a)
    (hτ : tau (M.𝒜 ∪ M.ℬ) = t) (hb : 1 ≤ t - a) {B : Finset V} (hB : B ∈ M.ℬ) :
    (B ∩ M.X).card + 2 * (t - a) ≤ k + 1 := by
  have hsplit := M.B_card_split hB
  -- `T ⊆ B ∩ Y` de tamaño `min (b-1) |B ∩ Y|`
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
    (show min (t - a - 1) (B ∩ M.Y).card ≤ (B ∩ M.Y).card from Nat.min_le_right _ _)
  have hTnot : ¬ ∀ B' ∈ M.ℬ, ∃ x ∈ T, x ∈ B' ∩ M.Y := by
    intro h
    have := M.mainpart_transversal hk1 hτA hτ T h
    have : T.card ≤ t - a - 1 := by rw [hTcard]; exact Nat.min_le_left _ _
    omega
  push Not at hTnot
  obtain ⟨B', hB', hTB'⟩ := hTnot
  set I := (B ∩ M.Y) ∩ (B' ∩ M.Y) with hI
  have hIhit : ∀ B'' ∈ M.ℬ, ∃ x ∈ I, x ∈ B'' ∩ M.Y := by
    intro B'' hB''
    obtain ⟨x, hx⟩ := M.three B hB B' hB' B'' hB''
    simp only [Finset.mem_inter] at hx
    exact ⟨x, by simp [hI, hx], by simp [hx]⟩
  have hIcard : t - a ≤ I.card := by
    have := M.mainpart_transversal hk1 hτA hτ I hIhit
    omega
  have hdis : Disjoint T I := by
    rw [Finset.disjoint_left]
    intro x hxT hxI
    exact hTB' x hxT (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hxI).2).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hxI).2).2⟩)
  have hsub : T ∪ I ⊆ B ∩ M.Y := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hTsub h
    · exact (Finset.mem_inter.mp h).1
  have hcardU := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hcardU
  -- si `|B ∩ Y| ≤ b - 1`, `T = B ∩ Y` y `I = ∅`
  have hTc : T.card = min (t - a - 1) (B ∩ M.Y).card := hTcard
  omega

end TwoBlock

end Erdos644
