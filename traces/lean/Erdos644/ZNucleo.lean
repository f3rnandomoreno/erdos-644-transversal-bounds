import Erdos644.Codex013d

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

/-- **Cierre.** Cinco o menos aristas de `𝒜` evitadoras de piezas que cubren una arista `A₀`,
más hasta `6 - m` aristas de `H`, tienen una transversal de ≤ 2 puntos contenida en `X`. -/
theorem finish_Z [Fintype V] {H 𝒜 : Finset (Finset V)} {X : Finset V} (h𝒜H : 𝒜 ⊆ H)
    (hAX : ∀ A ∈ 𝒜, A ⊆ X) {a : ℕ} (hτA : a ≤ tau 𝒜) (hP7 : P7 H) {A₀ : Finset V}
    (hA₀ : A₀ ∈ 𝒜) {m : ℕ} (S : Fin m → Finset V) (hS : ∀ j, (S j).card < a)
    (hcov : ∀ x ∈ A₀, ∃ j, x ∈ S j) (D : Finset (Finset V)) (hD : D ⊆ H)
    (hcard : m + 1 + D.card ≤ 7) :
    ∃ Af : Fin m → Finset V, (∀ j, Disjoint (Af j) (S j)) ∧ ∃ T : Finset V, T.card ≤ 2 ∧
      (∀ z ∈ T, z ∈ X) ∧ (∃ z ∈ T, z ∈ A₀) ∧ (∀ j, ∃ z ∈ T, z ∈ Af j) ∧
      (∀ E ∈ D, ∃ z ∈ T, z ∈ E) := by
  obtain ⟨Af, hAf, hAfd⟩ := avoiders 𝒜 S (fun j => lt_of_lt_of_le (hS j) hτA)
  set F : Finset (Finset V) := insert A₀ (Finset.univ.image Af) with hF
  have hFsub : F ⊆ 𝒜 := by
    intro A hA
    rw [hF, Finset.mem_insert, Finset.mem_image] at hA
    rcases hA with rfl | ⟨j, -, rfl⟩
    · exact hA₀
    · exact hAf j
  have hsub : F ∪ D ⊆ H :=
    Finset.union_subset (hFsub.trans h𝒜H) hD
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
  have hTX := transversal_in_X (X := X) F (fun A hA => hAX A (hFsub hA)) hno T hT
    (fun A hA => htr A (Finset.mem_union_left _ hA))
  refine ⟨Af, hAfd, T, hT, hTX, ?_, ?_, ?_⟩
  · exact htr A₀ (Finset.mem_union_left _ (by simp [hF]))
  · intro j; exact htr (Af j) (Finset.mem_union_left _ (by simp [hF]))
  · intro E hE; exact htr E (Finset.mem_union_right _ hE)

/-- Una transversal en `X` que corta a `B ∈ ℬ` corta a su parte ajena. -/
theorem hit_foreign_Z {X B T : Finset V} (hTX : ∀ z ∈ T, z ∈ X) (h : ∃ z ∈ T, z ∈ B) :
    ∃ z ∈ T, z ∈ B ∩ X := by
  obtain ⟨z, hz, hzB⟩ := h
  exact ⟨z, hz, Finset.mem_inter.mpr ⟨hzB, hTX z hz⟩⟩

/-- **Caso `3s < k`**: `A₀` evita `N₁ ∪ N₂` y se parte en cuatro piezas. -/
theorem case_small_Z [Fintype V] {k : ℕ} {H 𝒜 : Finset (Finset V)} {X : Finset V}
    (hunif : IsUniform H k) (h𝒜H : 𝒜 ⊆ H) (hAX : ∀ A ∈ 𝒜, A ⊆ X) {a : ℕ} (hτA : a ≤ tau 𝒜) (ha : 1 ≤ a)
    (hP7 : P7 H) {B₁ B₂ : Finset V} (hB₁ : B₁ ∈ H) (hB₂ : B₂ ∈ H)
    (hdis : Disjoint (B₂ ∩ X) (B₁ ∩ X))
    (hsmall : (B₁ ∩ X).card + (B₂ ∩ X).card ≤ a - 1) (h4 : k ≤ 4 * (a - 1)) : False := by
  have hU : ((B₁ ∩ X) ∪ (B₂ ∩ X)).card < tau 𝒜 := by
    have := Finset.card_union_le (B₁ ∩ X) (B₂ ∩ X)
    omega
  obtain ⟨A₀, hA₀, hA₀d⟩ := exists_reply (H := 𝒜) hU
  have hA₀c : A₀.card = k := hunif A₀ (h𝒜H hA₀)
  obtain ⟨S, hSc, hScov⟩ := split_cover 4 ((k + 3) / 4) A₀ (by omega)
  obtain ⟨Af, hAfd, T, hT, hTX, hA0T, hAfT, hDT⟩ := finish_Z h𝒜H hAX hτA hP7 hA₀ S
    (fun j => by have := hSc j; omega) hScov {B₁, B₂}
    (by intro E hE; simp only [Finset.mem_insert, Finset.mem_singleton] at hE
        rcases hE with rfl | rfl <;> assumption)
    (by have := Finset.card_insert_le B₁ ({B₂} : Finset (Finset V)); simp at this; omega)
  obtain ⟨u1, u2, hu1T, hu2T, hu1, hu2, hall⟩ := endgame hT hdis.symm
    (hit_foreign_Z hTX (hDT B₁ (by simp))) (hit_foreign_Z hTX (hDT B₂ (by simp)))
  obtain ⟨z, hzT, hzA⟩ := hA0T
  have hd := Finset.disjoint_left.mp hA₀d hzA
  rcases hall z hzT with rfl | rfl
  · exact hd (Finset.mem_union_left _ hu1)
  · exact hd (Finset.mem_union_right _ hu2)

/-- **Caso `3s ≥ k`** (con `s = a − 1`): `A₀` evita parte de `N₁, N₂`, y tres evitadoras más
una arista `E₀ ∈ H` que evita `(N₁ ∪ N₂) ∖ (R₁ ∪ R₂)`. -/
theorem case_large_Z [Fintype V] {k : ℕ} {H 𝒜 : Finset (Finset V)} {X : Finset V}
    (hunif : IsUniform H k) (h𝒜H : 𝒜 ⊆ H) (hAX : ∀ A ∈ 𝒜, A ⊆ X) {a t : ℕ}
    (hτA : a ≤ tau 𝒜) (hτ : t ≤ tau H)
    (ha : 1 ≤ a) (hP7 : P7 H) {B₁ B₂ : Finset V} (hB₁ : B₁ ∈ H) (hB₂ : B₂ ∈ H)
    (hdis : Disjoint (B₁ ∩ X) (B₂ ∩ X))
    (hk : 24 ≤ k) (ht1 : t ≤ k + 1) (h1 : 3 * k + 12 ≤ 4 * t)
    (h2 : k + 2 * a + (k + 4) / 5 + 2 ≤ 3 * t)
    (hq1 : (B₁ ∩ X).card + 2 * (t - a) ≤ k + 1)
    (hq2 : (B₂ ∩ X).card + 2 * (t - a) ≤ k + 1)
    (h3s : k ≤ 3 * (a - 1)) : False := by
  set N1 := B₁ ∩ X with hN1
  set N2 := B₂ ∩ X with hN2
  obtain ⟨s, hs⟩ : ∃ s, s = a - 1 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = s / 2 := ⟨_, rfl⟩
  -- prohibiciones previas: `min p q_i` puntos de cada `N_i`
  obtain ⟨U1, hU1sub, hU1c⟩ := Finset.exists_subset_card_eq (show min p N1.card ≤ N1.card from Nat.min_le_right _ _)
  obtain ⟨U2, hU2sub, hU2c⟩ := Finset.exists_subset_card_eq (show min p N2.card ≤ N2.card from Nat.min_le_right _ _)
  have hUlt : (U1 ∪ U2).card < tau 𝒜 := by
    have := Finset.card_union_le U1 U2
    have e1 : min p N1.card ≤ p := Nat.min_le_left _ _
    have e2 : min p N2.card ≤ p := Nat.min_le_left _ _
    omega
  obtain ⟨A₀, hA₀, hA₀d⟩ := exists_reply (H := 𝒜) hUlt
  have hA₀c : A₀.card = k := hunif A₀ (h𝒜H hA₀)
  have hA₀X : A₀ ⊆ X := hAX A₀ hA₀
  set W1 := N1 ∩ A₀ with hW1
  set W2 := N2 ∩ A₀ with hW2
  have hU1d : Disjoint U1 A₀ := by
    rw [Finset.disjoint_left]
    intro x hxU hxA
    exact (Finset.disjoint_left.mp hA₀d) hxA (Finset.mem_union_left _ hxU)
  have hU2d : Disjoint U2 A₀ := by
    rw [Finset.disjoint_left]
    intro x hxU hxA
    exact (Finset.disjoint_left.mp hA₀d) hxA (Finset.mem_union_right _ hxU)
  -- cotas de `W_i = N_i ∩ A₀`
  have hW1c : W1.card + min p N1.card ≤ N1.card := by
    have hd : Disjoint W1 U1 := by
      rw [Finset.disjoint_left]
      intro x hxW hxU
      exact (Finset.disjoint_left.mp hU1d) hxU (Finset.mem_inter.mp hxW).2
    have hsub : W1 ∪ U1 ⊆ N1 := Finset.union_subset Finset.inter_subset_left hU1sub
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd] at this
    omega
  have hW2c : W2.card + min p N2.card ≤ N2.card := by
    have hd : Disjoint W2 U2 := by
      rw [Finset.disjoint_left]
      intro x hxW hxU
      exact (Finset.disjoint_left.mp hU2d) hxU (Finset.mem_inter.mp hxW).2
    have hsub : W2 ∪ U2 ⊆ N2 := Finset.union_subset Finset.inter_subset_left hU2sub
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd] at this
    omega
  -- `r` y los conjuntos `R_i ⊆ N_i ∖ A₀`
  obtain ⟨r, hr⟩ : ∃ r, r = N1.card + N2.card - (t - 1) := ⟨_, rfl⟩
  have hR1avail : min p N1.card ≤ (N1 \ A₀).card := by
    have : U1 ⊆ N1 \ A₀ := fun x hx => Finset.mem_sdiff.mpr ⟨hU1sub hx,
      fun hxA => (Finset.disjoint_left.mp hU1d) hx hxA⟩
    have := Finset.card_le_card this
    omega
  have hR2avail : min p N2.card ≤ (N2 \ A₀).card := by
    have : U2 ⊆ N2 \ A₀ := fun x hx => Finset.mem_sdiff.mpr ⟨hU2sub hx,
      fun hxA => (Finset.disjoint_left.mp hU2d) hx hxA⟩
    have := Finset.card_le_card this
    omega
  -- desigualdades numéricas (las de Codex 013, comprobadas por `omega`)
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := arith_large k t a N1.card N2.card s p r ha hk ht1 h1 h2 hq1 hq2 h3s hs hp hr
  obtain ⟨R1, hR1sub, hR1c⟩ := Finset.exists_subset_card_eq (show r / 2 ≤ (N1 \ A₀).card by omega)
  obtain ⟨R2, hR2sub, hR2c⟩ := Finset.exists_subset_card_eq (show (r + 1) / 2 ≤ (N2 \ A₀).card by omega)
  have hR1N : R1 ⊆ N1 := fun x hx => (Finset.mem_sdiff.mp (hR1sub hx)).1
  have hR2N : R2 ⊆ N2 := fun x hx => (Finset.mem_sdiff.mp (hR2sub hx)).1
  have hR1A : ∀ x ∈ R1, x ∉ A₀ := fun x hx => (Finset.mem_sdiff.mp (hR1sub hx)).2
  have hR2A : ∀ x ∈ R2, x ∉ A₀ := fun x hx => (Finset.mem_sdiff.mp (hR2sub hx)).2
  have hN12 : Disjoint N1 N2 := hdis
  have hR12 : Disjoint R1 R2 := Finset.disjoint_of_subset_left hR1N
    (Finset.disjoint_of_subset_right hR2N hN12)
  have hW12 : Disjoint W1 W2 := Finset.disjoint_of_subset_left Finset.inter_subset_left
    (Finset.disjoint_of_subset_right Finset.inter_subset_left hN12)
  -- `E₀ ∈ H` evita `(N₁ ∪ N₂) ∖ (R₁ ∪ R₂)`
  have hZc : ((N1 ∪ N2) \ (R1 ∪ R2)).card ≤ t - 1 := by
    have hsub : R1 ∪ R2 ⊆ N1 ∪ N2 := Finset.union_subset_union hR1N hR2N
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hR12,
      Finset.card_union_of_disjoint hN12]
    omega
  have htpos : 1 ≤ t := by omega
  obtain ⟨E₀, hE₀, hE₀d⟩ := exists_reply (H := H) (S := (N1 ∪ N2) \ (R1 ∪ R2))
    (lt_of_lt_of_le (by omega) hτ)
  -- bases y reparto
  set Bb1 := R1 ∪ W2 with hBb1
  set Bb2 := W1 ∪ R2 with hBb2
  set Uc := A₀ \ (W1 ∪ W2) with hUc
  have hBb1c : Bb1.card ≤ r / 2 + W2.card :=
    (Finset.card_union_le R1 W2).trans (by rw [hR1c])
  have hBb2c : Bb2.card ≤ W1.card + (r + 1) / 2 :=
    (Finset.card_union_le W1 R2).trans (by rw [hR2c])
  have hUcc : Uc.card + (W1.card + W2.card) = k := by
    have hsub : W1 ∪ W2 ⊆ A₀ := Finset.union_subset Finset.inter_subset_right
      Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hW12, hUc, Finset.card_sdiff_add_card_eq_card hsub, hA₀c]
  obtain ⟨S1, S2, S3, hB1S, hB2S, hUS, hS1, hS2, hS3⟩ := distribute3 Uc Bb1 Bb2 s
    (hBb1c.trans (le_trans (Nat.add_le_add_left (Nat.le_sub_of_add_le hW2c) _) n3))
    (hBb2c.trans (le_trans (Nat.add_le_add_right (Nat.le_sub_of_add_le hW1c) _) n4))
    (arith_tot _ _ _ _ _ r k s hBb1c hBb2c hUcc n5)
  have hSlt : s < a := by rw [hs]; exact Nat.sub_lt ha Nat.one_pos
  let S : Fin 3 → Finset V := ![S1, S2, S3]
  have hSc : ∀ j, (S j).card < a := by
    intro j; fin_cases j
    · exact lt_of_le_of_lt hS1 hSlt
    · exact lt_of_le_of_lt hS2 hSlt
    · exact lt_of_le_of_lt hS3 hSlt
  have hcov : ∀ x ∈ A₀, ∃ j, x ∈ S j := by
    intro x hx
    by_cases hxW : x ∈ W1 ∪ W2
    · rcases Finset.mem_union.mp hxW with h | h
      · exact ⟨1, by simpa [S] using hB2S (Finset.mem_union_left _ h)⟩
      · exact ⟨0, by simpa [S] using hB1S (Finset.mem_union_right _ h)⟩
    · have hxU : x ∈ Uc := Finset.mem_sdiff.mpr ⟨hx, hxW⟩
      rcases Finset.mem_union.mp (hUS hxU) with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact ⟨0, by simpa [S] using h⟩
        · exact ⟨1, by simpa [S] using h⟩
      · exact ⟨2, by simpa [S] using h⟩
  have hDsub : ({E₀, B₁, B₂} : Finset (Finset V)) ⊆ H := by
    intro E hE
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with rfl | rfl | rfl
    · exact hE₀
    · exact hB₁
    · exact hB₂
  have hDc : ({E₀, B₁, B₂} : Finset (Finset V)).card ≤ 3 := by
    have h2' : ({B₁, B₂} : Finset (Finset V)).card ≤ 2 :=
      (Finset.card_insert_le B₁ ({B₂} : Finset (Finset V))).trans (by simp)
    exact (Finset.card_insert_le E₀ ({B₁, B₂} : Finset (Finset V))).trans
      (Nat.succ_le_succ h2')
  obtain ⟨Af, hAfd, T, hT, hTX, hA0T, hAfT, hDT⟩ :=
    finish_Z h𝒜H hAX hτA hP7 hA₀ S hSc hcov {E₀, B₁, B₂} hDsub
      (le_trans (Nat.add_le_add_left hDc (3 + 1)) (le_of_eq rfl))
  obtain ⟨u1, u2, hu1T, hu2T, hu1, hu2, hall⟩ := endgame hT hN12
    (hit_foreign_Z hTX (hDT B₁ (by simp))) (hit_foreign_Z hTX (hDT B₂ (by simp)))
  -- `E₀` corta a `T`
  obtain ⟨ze, hzeT, hzeE⟩ := hDT E₀ (by simp)
  have hE₀hit : (ze = u1 ∧ u1 ∈ R1) ∨ (ze = u2 ∧ u2 ∈ R2) := by
    have hnot : ze ∉ (N1 ∪ N2) \ (R1 ∪ R2) := fun h => (Finset.disjoint_left.mp hE₀d) hzeE h
    rcases hall ze hzeT with rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      by_contra hn
      exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hu1, fun h => by
        rcases Finset.mem_union.mp h with h | h
        · exact hn h
        · exact (Finset.disjoint_left.mp hN12) hu1 (hR2N h)⟩)
    · right
      refine ⟨rfl, ?_⟩
      by_contra hn
      exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hu2, fun h => by
        rcases Finset.mem_union.mp h with h | h
        · exact (Finset.disjoint_left.mp hN12) (hR1N h) hu2
        · exact hn h⟩)
  -- `A₀` corta a `T`
  obtain ⟨za, hzaT, hzaA⟩ := hA0T
  have hA₀hit : (za = u1 ∧ u1 ∈ W1) ∨ (za = u2 ∧ u2 ∈ W2) := by
    rcases hall za hzaT with rfl | rfl
    · exact Or.inl ⟨rfl, Finset.mem_inter.mpr ⟨hu1, hzaA⟩⟩
    · exact Or.inr ⟨rfl, Finset.mem_inter.mpr ⟨hu2, hzaA⟩⟩
  have hAf0 := Finset.disjoint_left.mp (hAfd 0)
  have hAf1 := Finset.disjoint_left.mp (hAfd 1)
  obtain ⟨zf0, hzf0T, hzf0⟩ := hAfT 0
  obtain ⟨zf1, hzf1T, hzf1⟩ := hAfT 1
  have hS1sub : ∀ x, x ∈ Bb1 → x ∈ S1 := fun x hx => hB1S hx
  have hS2sub : ∀ x, x ∈ Bb2 → x ∈ S2 := fun x hx => hB2S hx
  rcases hE₀hit with ⟨-, hR⟩ | ⟨-, hR⟩ <;> rcases hA₀hit with ⟨-, hW⟩ | ⟨-, hW⟩
  · exact hR1A u1 hR (Finset.mem_inter.mp hW).2
  · -- u₁ ∈ R₁, u₂ ∈ W₂: la primera evitadora no corta a `T`
    have h1 : u1 ∈ S1 := hS1sub u1 (Finset.mem_union_left _ hR)
    have h2 : u2 ∈ S1 := hS1sub u2 (Finset.mem_union_right _ hW)
    rcases hall zf0 hzf0T with rfl | rfl
    · exact hAf0 hzf0 (by simpa [S] using h1)
    · exact hAf0 hzf0 (by simpa [S] using h2)
  · -- u₂ ∈ R₂, u₁ ∈ W₁
    have h1 : u1 ∈ S2 := hS2sub u1 (Finset.mem_union_left _ hW)
    have h2 : u2 ∈ S2 := hS2sub u2 (Finset.mem_union_right _ hR)
    rcases hall zf1 hzf1T with rfl | rfl
    · exact hAf1 hzf1 (by simpa [S] using h1)
    · exact hAf1 hzf1 (by simpa [S] using h2)
  · exact hR2A u2 hR (Finset.mem_inter.mp hW).2


end Erdos644
