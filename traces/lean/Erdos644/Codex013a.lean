import Erdos644.Defs
import Erdos644.Cobertura
import Erdos644.LemaP
import Erdos644.FanoDos

set_option linter.unusedSectionVars false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

/-- Si `z1 ≠ z2` están en `T` y `|T| ≤ 2`, todo punto de `T` es `z1` o `z2`. -/
theorem pair_of_card_le_two {T : Finset V} (hT : T.card ≤ 2) {z1 z2 : V} (h1 : z1 ∈ T)
    (h2 : z2 ∈ T) (hne : z1 ≠ z2) : ∀ z ∈ T, z = z1 ∨ z = z2 := by
  intro z hz
  by_contra hcon
  push Not at hcon
  have hsub : ({z, z1, z2} : Finset V) ⊆ T := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard : ({z, z1, z2} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hcon.1, hcon.2]),
      Finset.card_insert_of_notMem (by simpa using hne)]
    simp
  have := Finset.card_le_card hsub
  omega

/-- Transversal mínima: su tamaño es `τ`. -/
theorem exists_min_transversal [Fintype V] (H : Finset (Finset V)) (hE : ∀ E ∈ H, E.Nonempty) :
    ∃ X : Finset V, IsTransversal H X ∧ X.card = tau H := by
  have hmem : tau H ∈ {n : ℕ | ∃ X : Finset V, IsTransversal H X ∧ X.card = n} :=
    Nat.sInf_mem ⟨_, _, isTransversal_univ hE, rfl⟩
  exact hmem

/-- **(2a)** Bajo `P₇`, una familia `k`-uniforme cumple `τ ≤ k + 1`. -/
theorem tau_le_succ_of_P7 (H : Finset (Finset V)) (k : ℕ) (hu : IsUniform H k) (hP7 : P7 H) :
    tau H ≤ k + 1 := by
  by_contra hcon
  push Not at hcon
  have hnonempty : H.Nonempty := by
    by_contra hH
    rw [Finset.not_nonempty_iff_eq_empty] at hH
    have : IsTransversal H ∅ := by intro E hE; simp [hH] at hE
    have := tau_le_card this
    simp at this
    omega
  obtain ⟨E, hE⟩ := hnonempty
  by_cases hint : ∀ F ∈ H, ¬ Disjoint E F
  · have : IsTransversal H E := by
      intro F hF
      have := hint F hF
      rw [Finset.not_disjoint_iff] at this
      obtain ⟨x, hxE, hxF⟩ := this
      exact ⟨x, hxE, hxF⟩
    have := tau_le_card this
    rw [hu E hE] at this
    omega
  · push Not at hint
    obtain ⟨F, hF, hdisj⟩ := hint
    have hEc := hu E hE
    have hFc := hu F hF
    obtain ⟨Ea, hEac, hEav⟩ := split_cover 2 ((k + 1) / 2) E (by omega)
    obtain ⟨Fb, hFbc, hFbv⟩ := split_cover 2 ((k + 1) / 2) F (by omega)
    have hZ : ∀ p : Fin 2 × Fin 2, (Ea p.1 ∪ Fb p.2).card < tau H := by
      intro p
      have := Finset.card_union_le (Ea p.1) (Fb p.2)
      have h1 := hEac p.1
      have h2 := hFbc p.2
      omega
    choose G hGmem hGdisj using fun p : Fin 2 × Fin 2 => exists_reply (H := H) (hZ p)
    set S : Finset (Finset V) := insert E (insert F (Finset.univ.image G)) with hS
    have hSsub : S ⊆ H := by
      intro D hD
      rw [hS, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hD
      rcases hD with rfl | rfl | ⟨p, -, rfl⟩
      · exact hE
      · exact hF
      · exact hGmem p
    have hScard : S.card ≤ 7 := by
      have h1 := Finset.card_insert_le E (insert F (Finset.univ.image G))
      have h2 := Finset.card_insert_le F (Finset.univ.image G)
      have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 2 × Fin 2))) (f := G)
      simp at h3
      rw [hS]; omega
    obtain ⟨T, hT, htr⟩ := hP7 S hSsub hScard
    obtain ⟨z1, hz1T, hz1E⟩ := htr E (by simp [hS])
    obtain ⟨z2, hz2T, hz2F⟩ := htr F (by simp [hS])
    have hne : z1 ≠ z2 := fun h => (Finset.disjoint_left.mp hdisj) hz1E (h ▸ hz2F)
    have hpair := pair_of_card_le_two hT hz1T hz2T hne
    obtain ⟨i, hi⟩ := hEav z1 hz1E
    obtain ⟨j, hj⟩ := hFbv z2 hz2F
    obtain ⟨z, hzT, hzG⟩ := htr (G (i, j)) (by simp [hS])
    have hd := Finset.disjoint_left.mp (hGdisj (i, j))
    rcases hpair z hzT with rfl | rfl
    · exact hd hzG (Finset.mem_union_left _ hi)
    · exact hd hzG (Finset.mem_union_right _ hj)

/-- **(2b)** Bajo `P₇` (y aristas de tamaño ≤ k), `τ(H^E) ≤ ⌈k/5⌉ = (k+4)/5`. -/
theorem tau_disjoint_le (H : Finset (Finset V)) (k : ℕ) (hrank : RankLE H k) (hP7 : P7 H)
    (E : Finset V) (hE : E ∈ H) : tau (H.filter (fun F => Disjoint F E)) ≤ (k + 4) / 5 := by
  by_contra hcon
  push Not at hcon
  exact lemma_P H k hrank E hE (by omega) hP7

/-- Reparto de `Uc` entre tres consultas con bases `B1`, `B2` ya ocupadas. -/
theorem distribute3 (Uc B1 B2 : Finset V) (s : ℕ) (h1 : B1.card ≤ s) (h2 : B2.card ≤ s)
    (htot : B1.card + B2.card + Uc.card ≤ 3 * s) :
    ∃ S1 S2 S3 : Finset V, B1 ⊆ S1 ∧ B2 ⊆ S2 ∧ Uc ⊆ S1 ∪ S2 ∪ S3 ∧ S1.card ≤ s ∧ S2.card ≤ s ∧
      S3.card ≤ s := by
  obtain ⟨U1, U', hU1, hU', hcov, hc1, hc'⟩ :=
    split2_sub Uc (s - B1.card) ((s - B2.card) + s) (by omega)
  obtain ⟨U2, U3, hU2, hU3, hcov', hc2, hc3⟩ := split2_sub U' (s - B2.card) s hc'
  refine ⟨B1 ∪ U1, B2 ∪ U2, U3, Finset.subset_union_left, Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp (hcov hx) with h | h
    · simp [h]
    · rcases Finset.mem_union.mp (hcov' h) with h' | h'
      · simp [h']
      · simp [h']
  · exact (Finset.card_union_le _ _).trans (by omega)
  · exact (Finset.card_union_le _ _).trans (by omega)
  · exact hc3

/-- Aristas de `𝒜` evitadoras de cada pieza (de tamaño `< τ(𝒜)`). -/
theorem avoiders (𝒜 : Finset (Finset V)) {m : ℕ} (S : Fin m → Finset V)
    (hS : ∀ j, (S j).card < tau 𝒜) :
    ∃ Af : Fin m → Finset V, (∀ j, Af j ∈ 𝒜) ∧ ∀ j, Disjoint (Af j) (S j) := by
  choose Af hAf hAfd using fun j => exists_reply (H := 𝒜) (hS j)
  exact ⟨Af, hAf, hAfd⟩

/-- Si los `A ∈ F` están en `X` y no tienen punto común, toda transversal de ≤ 2 puntos de `F`
está contenida en `X`. -/
theorem transversal_in_X {X : Finset V} (F : Finset (Finset V)) (hFX : ∀ A ∈ F, A ⊆ X)
    (hno : ∀ x, ∃ A ∈ F, x ∉ A) (T : Finset V) (hT : T.card ≤ 2)
    (hhit : ∀ A ∈ F, ∃ z ∈ T, z ∈ A) : ∀ z ∈ T, z ∈ X := by
  intro z hz
  by_contra hzX
  have hcard : (T.erase z).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hz]; omega
  -- cada `A ∈ F` se corta con `T ∖ {z}`, que tiene a lo sumo un punto
  have hhit' : ∀ A ∈ F, ∃ w ∈ T.erase z, w ∈ A := by
    intro A hA
    obtain ⟨w, hwT, hwA⟩ := hhit A hA
    refine ⟨w, Finset.mem_erase.mpr ⟨?_, hwT⟩, hwA⟩
    rintro rfl
    exact hzX (hFX A hA hwA)
  obtain ⟨A0, hA0, -⟩ := hno z
  obtain ⟨w, hw, -⟩ := hhit' A0 hA0
  obtain ⟨A1, hA1, hwA1⟩ := hno w
  obtain ⟨w', hw', hw'A1⟩ := hhit' A1 hA1
  have := Finset.card_le_one.mp hcard w hw w' hw'
  exact hwA1 (this ▸ hw'A1)

end Erdos644
