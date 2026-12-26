import Erdos644.Codex013b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

/-- Dos puntos de `T` (|T| ≤ 2) que cortan a dos conjuntos disjuntos `N1, N2` forman todo `T`. -/
theorem endgame {T N1 N2 : Finset V} (hT : T.card ≤ 2) (hdisj : Disjoint N1 N2)
    (h1 : ∃ z ∈ T, z ∈ N1) (h2 : ∃ z ∈ T, z ∈ N2) :
    ∃ u1 u2, u1 ∈ T ∧ u2 ∈ T ∧ u1 ∈ N1 ∧ u2 ∈ N2 ∧ ∀ z ∈ T, z = u1 ∨ z = u2 := by
  obtain ⟨u1, hu1T, hu1⟩ := h1
  obtain ⟨u2, hu2T, hu2⟩ := h2
  have hne : u1 ≠ u2 := fun h => (Finset.disjoint_left.mp hdisj) hu1 (h ▸ hu2)
  exact ⟨u1, u2, hu1T, hu2T, hu1, hu2, pair_of_card_le_two hT hu1T hu2T hne⟩

namespace TwoBlock

variable {k : ℕ} (M : TwoBlock V k)

/-- **Cierre.** Cinco o menos aristas de `𝒜` evitadoras de piezas que cubren una arista `A₀`,
más hasta `6 - m` aristas de `H`, tienen una transversal de ≤ 2 puntos contenida en `X`. -/
theorem finish [Fintype V] {a : ℕ} (hτA : tau M.𝒜 = a) (hP7 : P7 (M.𝒜 ∪ M.ℬ)) {A₀ : Finset V}
    (hA₀ : A₀ ∈ M.𝒜) {m : ℕ} (S : Fin m → Finset V) (hS : ∀ j, (S j).card < a)
    (hcov : ∀ x ∈ A₀, ∃ j, x ∈ S j) (D : Finset (Finset V)) (hD : D ⊆ M.𝒜 ∪ M.ℬ)
    (hcard : m + 1 + D.card ≤ 7) :
    ∃ Af : Fin m → Finset V, (∀ j, Disjoint (Af j) (S j)) ∧ ∃ T : Finset V, T.card ≤ 2 ∧
      (∀ z ∈ T, z ∈ M.X) ∧ (∃ z ∈ T, z ∈ A₀) ∧ (∀ j, ∃ z ∈ T, z ∈ Af j) ∧
      (∀ E ∈ D, ∃ z ∈ T, z ∈ E) := by
  obtain ⟨Af, hAf, hAfd⟩ := avoiders M.𝒜 S (fun j => hτA ▸ hS j)
  set F : Finset (Finset V) := insert A₀ (Finset.univ.image Af) with hF
  have hFsub : F ⊆ M.𝒜 := by
    intro A hA
    rw [hF, Finset.mem_insert, Finset.mem_image] at hA
    rcases hA with rfl | ⟨j, -, rfl⟩
    · exact hA₀
    · exact hAf j
  have hsub : F ∪ D ⊆ M.𝒜 ∪ M.ℬ :=
    Finset.union_subset (hFsub.trans Finset.subset_union_left) hD
  have hc : (F ∪ D).card ≤ 7 := by
    have h1 := Finset.card_union_le F D
    have h2 : F.card ≤ (Finset.univ.image Af).card + 1 := Finset.card_insert_le A₀ _
    have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := Af)
    simp at h3
    omega
  obtain ⟨T, hT, htr⟩ := hP7 (F ∪ D) hsub hc
  have hno : ∀ x, ∃ A ∈ F, x ∉ A := by
    intro x
    by_cases hx : x ∈ A₀
    · obtain ⟨j, hj⟩ := hcov x hx
      refine ⟨Af j, by simp [hF], ?_⟩
      exact fun h => (Finset.disjoint_left.mp (hAfd j)) h hj
    · exact ⟨A₀, by simp [hF], hx⟩
  have hTX := transversal_in_X (X := M.X) F (fun A hA => M.A_sub A (hFsub hA)) hno T hT
    (fun A hA => htr A (Finset.mem_union_left _ hA))
  refine ⟨Af, hAfd, T, hT, hTX, ?_, ?_, ?_⟩
  · exact htr A₀ (Finset.mem_union_left _ (by simp [hF]))
  · intro j; exact htr (Af j) (Finset.mem_union_left _ (by simp [hF]))
  · intro E hE; exact htr E (Finset.mem_union_right _ hE)

/-- Una transversal en `X` que corta a `B ∈ ℬ` corta a su parte ajena. -/
theorem hit_foreign {B T : Finset V} (hTX : ∀ z ∈ T, z ∈ M.X) (h : ∃ z ∈ T, z ∈ B) :
    ∃ z ∈ T, z ∈ B ∩ M.X := by
  obtain ⟨z, hz, hzB⟩ := h
  exact ⟨z, hz, Finset.mem_inter.mpr ⟨hzB, hTX z hz⟩⟩

/-- **Caso `3s < k`**: `A₀` evita `N₁ ∪ N₂` y se parte en cuatro piezas. -/
theorem case_small [Fintype V] {a : ℕ} (hτA : tau M.𝒜 = a) (ha : 1 ≤ a)
    (hP7 : P7 (M.𝒜 ∪ M.ℬ)) {B₁ B₂ : Finset V} (hB₁ : B₁ ∈ M.ℬ) (hB₂ : B₂ ∈ M.ℬ)
    (hdis : Disjoint (B₂ ∩ M.X) (B₁ ∩ M.X))
    (hsmall : (B₁ ∩ M.X).card + (B₂ ∩ M.X).card ≤ a - 1) (h4 : k ≤ 4 * (a - 1)) : False := by
  have hU : ((B₁ ∩ M.X) ∪ (B₂ ∩ M.X)).card < tau M.𝒜 := by
    have := Finset.card_union_le (B₁ ∩ M.X) (B₂ ∩ M.X)
    omega
  obtain ⟨A₀, hA₀, hA₀d⟩ := exists_reply (H := M.𝒜) hU
  have hA₀c : A₀.card = k := M.unif A₀ (Finset.mem_union_left _ hA₀)
  obtain ⟨S, hSc, hScov⟩ := split_cover 4 ((k + 3) / 4) A₀ (by omega)
  obtain ⟨Af, hAfd, T, hT, hTX, hA0T, hAfT, hDT⟩ := M.finish hτA hP7 hA₀ S
    (fun j => by have := hSc j; omega) hScov {B₁, B₂}
    (by intro E hE; simp only [Finset.mem_insert, Finset.mem_singleton] at hE
        rcases hE with rfl | rfl <;> exact Finset.mem_union_right _ ‹_›)
    (by have := Finset.card_insert_le B₁ ({B₂} : Finset (Finset V)); simp at this; omega)
  obtain ⟨u1, u2, hu1T, hu2T, hu1, hu2, hall⟩ := endgame hT hdis.symm
    (M.hit_foreign hTX (hDT B₁ (by simp))) (M.hit_foreign hTX (hDT B₂ (by simp)))
  obtain ⟨z, hzT, hzA⟩ := hA0T
  have hd := Finset.disjoint_left.mp hA₀d hzA
  rcases hall z hzT with rfl | rfl
  · exact hd (Finset.mem_union_left _ hu1)
  · exact hd (Finset.mem_union_right _ hu2)

end TwoBlock

end Erdos644
