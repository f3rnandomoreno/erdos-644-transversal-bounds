import Erdos644.ZNucleo
import Erdos644.ZArith

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

/-- `𝒩`: aristas de `H` no contenidas en `X` cuya traza en `X` es mayor que `Q = k − 2(t−a) + 1`. -/
def fatEdges (H : Finset (Finset V)) (X : Finset V) (k a t : ℕ) : Finset (Finset V) :=
  H.filter (fun B => ¬ B ⊆ X ∧ k + 1 < (B ∩ X).card + 2 * (t - a))

/-- `H[X]`: aristas contenidas en `X`. -/
def inner (H : Finset (Finset V)) (X : Finset V) : Finset (Finset V) :=
  H.filter (fun A => A ⊆ X)

theorem tau_empty_le : tau (∅ : Finset (Finset V)) = 0 := by
  have h := tau_le_card (H := (∅ : Finset (Finset V))) (X := ∅) (by intro E hE; simp at hE)
  simpa using h

theorem tau_mono {F G : Finset (Finset V)} (hFG : F ⊆ G) [Fintype V]
    (hne : ∀ E ∈ G, E.Nonempty) : tau F ≤ tau G := by
  obtain ⟨T, hT, hc⟩ := exists_min_transversal G hne
  rw [← hc]
  exact tau_le_card (fun E hE => hT E (hFG hE))

/-- **Teorema Z.** -/
theorem teoremaZ [Fintype V] {k a t : ℕ} (H : Finset (Finset V)) (X : Finset V)
    (hunif : IsUniform H k) (hk : 24 ≤ k) (h1 : 3 * k + 12 ≤ 4 * t) (ht : t ≤ tau H)
    (ha : 1 ≤ a) (haX : a ≤ tau (inner H X))
    (hZ1 : k + 2 * a + (k + 4) / 5 + 2 ≤ 3 * t)
    (hZ2 : tau (fatEdges H X k a t) ≤ 3 * t - (k + 2 * a + (k + 4) / 5 + 2))
    (hZ3 : ∃ B₁ ∈ H, ¬ B₁ ⊆ X ∧ (B₁ ∩ X).card + 2 * (t - a) ≤ k + 1) :
    ¬ P7 H := by
  intro hP7
  have ht1 : t ≤ k + 1 := ht.trans (tau_le_succ_of_P7 H k hunif hP7)
  have hat : a ≤ t := by omega
  have hrank : RankLE H k := fun E hE => (hunif E hE).le
  have hne : ∀ E ∈ H, E.Nonempty := fun E hE => by
    apply Finset.card_pos.mp
    rw [hunif E hE]; omega
  obtain ⟨B₁, hB₁, hB₁X, hq1⟩ := hZ3
  -- Paso 0 (1+6): `L` transversal de `H^{B₁}` con `|L| ≤ ⌈k/5⌉`
  obtain ⟨L, hLtr, hLc⟩ := exists_min_transversal (H.filter (fun F => Disjoint F B₁))
    (fun E hE => hne E (Finset.mem_filter.mp hE).1)
  have hLle : L.card ≤ (k + 4) / 5 := hLc ▸ tau_disjoint_le H k hrank hP7 B₁ hB₁
  -- `T` transversal de `𝒩` con `|T| ≤ σ`
  obtain ⟨T, hTtr, hTc⟩ := exists_min_transversal (fatEdges H X k a t)
    (fun E hE => hne E (Finset.mem_filter.mp hE).1)
  have hTle : T.card ≤ 3 * t - (k + 2 * a + (k + 4) / 5 + 2) := hTc ▸ hZ2
  -- Paso 1: `D = N₁ ∪ L ∪ T`
  obtain ⟨D, hD⟩ : ∃ D : Finset V, D = (B₁ ∩ X) ∪ L ∪ T := ⟨_, rfl⟩
  have hDle : D.card ≤ (B₁ ∩ X).card + L.card + T.card := by
    rw [hD]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hDc : D.card < tau H := by
    have : D.card < t := by omega
    exact lt_of_lt_of_le this ht
  obtain ⟨B₂, hB₂, hB₂d⟩ := exists_reply hDc
  have hB₂L : ∀ x ∈ L, x ∉ B₂ := fun x hx hxB =>
    (Finset.disjoint_left.mp hB₂d) hxB (by simp [hD, hx])
  have hB₂T : ∀ x ∈ T, x ∉ B₂ := fun x hx hxB =>
    (Finset.disjoint_left.mp hB₂d) hxB (by simp [hD, hx])
  have hB₂N : ∀ x ∈ B₁ ∩ X, x ∉ B₂ := fun x hx hxB =>
    (Finset.disjoint_left.mp hB₂d) hxB (by simp only [hD, Finset.mem_union]; exact Or.inl (Or.inl hx))
  -- `B₂ ⊄ X`
  have hB₂X : ¬ B₂ ⊆ X := by
    intro hsub
    by_cases hdj : Disjoint B₂ B₁
    · obtain ⟨x, hxL, hxB⟩ := hLtr B₂ (Finset.mem_filter.mpr ⟨hB₂, hdj⟩)
      exact hB₂L x hxL hxB
    · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hdj
      exact hB₂N x (Finset.mem_inter.mpr ⟨hx2, hsub hx1⟩) hx1
  -- `B₂ ∉ 𝒩`
  have hq2 : (B₂ ∩ X).card + 2 * (t - a) ≤ k + 1 := by
    by_contra hcon
    have hmem : B₂ ∈ fatEdges H X k a t :=
      Finset.mem_filter.mpr ⟨hB₂, hB₂X, by omega⟩
    obtain ⟨x, hxT, hxB⟩ := hTtr B₂ hmem
    exact hB₂T x hxT hxB
  have hdis : Disjoint (B₁ ∩ X) (B₂ ∩ X) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hB₂N x hx1 (Finset.mem_inter.mp hx2).1
  have h𝒜H : inner H X ⊆ H := Finset.filter_subset _ _
  have hAX : ∀ A ∈ inner H X, A ⊆ X := fun A hA => (Finset.mem_filter.mp hA).2
  by_cases hsmall : 3 * (a - 1) < k
  · obtain ⟨c1, c2⟩ := arith_caseA k t a (B₁ ∩ X).card (B₂ ∩ X).card ha hk h1 hZ1 hq1 hq2 hsmall
    exact case_small_Z hunif h𝒜H hAX haX ha hP7 hB₁ hB₂ hdis.symm c1 c2
  · exact case_large_Z hunif h𝒜H hAX haX ht ha hP7 hB₁ hB₂ hdis hk ht1 h1 hZ1 hq1 hq2
      (by omega)

end Erdos644
