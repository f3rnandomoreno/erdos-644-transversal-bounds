/-
Erdős 644 · Teorema `frac` de cores.tex (§5, prueba en §6): la cota (F)

  t ≤ k(4z − 1)/8 + 9/8

para toda familia finita no vacía de aristas no vacías de tamaño ≤ k con P₇ y todo
cubrimiento fraccionario `w` de peso `z`. Los pesos viven en cualquier cuerpo
ordenado `K` (en particular ℚ y ℝ).
-/
import Erdos644.Anchored

set_option linter.unusedSectionVars false
set_option linter.style.header false
set_option linter.unusedDecidableInType false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

/-- Los `n` puntos más pesados: existe `T ⊆ s` con `|T| = n` y todo punto de `s \ T`
pesa a lo sumo lo que cualquier punto de `T`. -/
theorem exists_heavy {K : Type*} [LinearOrder K] (w : V → K) (s : Finset V) (n : ℕ)
    (hn : n ≤ s.card) :
    ∃ T ⊆ s, T.card = n ∧ ∀ x ∈ T, ∀ y ∈ s, y ∉ T → w y ≤ w x := by
  induction n with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨T, hTs, hTc, hT⟩ := ih (by omega)
    have hne : (s \ T).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hTs]; omega
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (s \ T) w hne
    have hm' := Finset.mem_sdiff.mp hm
    refine ⟨insert m T, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hm'.1
      · exact hTs hx
    · rw [Finset.card_insert_of_notMem hm'.2, hTc]
    · intro x hx y hy hyT
      rw [Finset.mem_insert, not_or] at hyT
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hmax y (Finset.mem_sdiff.mpr ⟨hy, hyT.2⟩)
      · exact hT x hx y hy hyT.2

/-- **Núcleo de la §6.** Para `τ = B + 1` con `B ≥ 1`: con `T` los `B` puntos más pesados,
`μ = min_T w`, `A` una arista disjunta de `T`, `R = V \ (A ∪ T)` y `d = max_F |F ∩ R|`,
se obtienen las desigualdades de pesos, la cota (fweight) para una arista que realiza `d`
y la cota de camino (fpath) `4t ≤ 3k + 3d + 5` (Teorema `main` con `a = k`, `c = 0`). -/
theorem frac_core {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype V] (H : Finset (Finset V)) (k : ℕ)
    (hE : ∀ E ∈ H, E.Nonempty) (hk : RankLE H k) (hP7 : P7 H)
    (w : V → K) (hw : IsFracCover H w) (B : ℕ) (hB : tau H = B + 1) (hBpos : 0 < B) :
    ∃ (d : ℕ) (μ wA wT wR : K), d ≤ k ∧ 0 ≤ μ ∧ 1 ≤ (k : K) * μ ∧ 1 ≤ wA ∧
      wA ≤ (k : K) * μ ∧ (B : K) * μ ≤ wT ∧ 0 ≤ wR ∧ ∑ v, w v = wA + wT + wR ∧
      1 ≤ ((k : K) - d) * μ + (wT - B * μ) + wR ∧ 4 * (B + 1) ≤ 3 * k + 3 * d + 5 := by
  obtain ⟨hw0, hw1⟩ := hw
  have htV : tau H ≤ Fintype.card V := tau_le_card_univ hE
  -- los B puntos más pesados
  obtain ⟨T, -, hTc, hTh⟩ := exists_heavy w Finset.univ B (by simp; omega)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x0, hx0, hx0μ⟩ := Finset.exists_mem_eq_inf' hTne w
  set μ := T.inf' hTne w with hμdef
  have hμT : ∀ x ∈ T, μ ≤ w x := fun x hx => Finset.inf'_le w hx
  have hμout : ∀ y, y ∉ T → w y ≤ μ := by
    intro y hy; rw [hx0μ]; exact hTh x0 hx0 y (Finset.mem_univ y) hy
  have hμ0 : 0 ≤ μ := by rw [hx0μ]; exact hw0 x0
  -- la arista ancla A, disjunta de T
  obtain ⟨A, hA, hAT⟩ := exists_reply (H := H) (S := T) (by omega)
  set R : Finset V := Finset.univ \ (A ∪ T) with hRdef
  have hwA1 : 1 ≤ ∑ v ∈ A, w v := hw1 A hA
  have hwAk : ∑ v ∈ A, w v ≤ k * μ := by
    calc ∑ v ∈ A, w v ≤ ∑ v ∈ A, μ :=
          Finset.sum_le_sum (fun v hv => hμout v (Finset.disjoint_left.mp hAT hv))
      _ = A.card * μ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * μ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk A hA) hμ0
  have hwT : (B : K) * μ ≤ ∑ v ∈ T, w v := by
    calc (B : K) * μ = ∑ v ∈ T, μ := by simp [hTc]
      _ ≤ _ := Finset.sum_le_sum hμT
  have hwR0 : 0 ≤ ∑ v ∈ R, w v := Finset.sum_nonneg (fun v _ => hw0 v)
  have hzsplit : ∑ v, w v = ∑ v ∈ A, w v + ∑ v ∈ T, w v + ∑ v ∈ R, w v := by
    rw [← Finset.sum_union hAT, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hkμ : (1 : K) ≤ k * μ := hwA1.trans hwAk
  have hR : ∀ F ∈ H, (F ∩ R).card ≤ H.sup (fun F => (F ∩ R).card) :=
    fun F hF => Finset.le_sup (f := fun F => (F ∩ R).card) hF
  have hdk : H.sup (fun F => (F ∩ R).card) ≤ k :=
    Finset.sup_le (fun F hF => (Finset.card_le_card Finset.inter_subset_left).trans (hk F hF))
  have hcov : ∀ v, v ∈ A ∨ v ∈ T ∨ v ∈ R := by
    intro v
    by_cases hvA : v ∈ A
    · exact Or.inl hvA
    by_cases hvT : v ∈ T
    · exact Or.inr (Or.inl hvT)
    exact Or.inr (Or.inr (by simp [hRdef, hvA, hvT]))
  have hpath := (anchored_bound_gen0 H hP7 A hA T R hcov k 0
    (H.sup (fun F => (F ∩ R).card)) (hk A hA) (by omega) hR hdk).1
  obtain ⟨F, hF, hFd⟩ := Finset.exists_mem_eq_sup H ⟨A, hA⟩ (fun F => (F ∩ R).card)
  set d := H.sup (fun F => (F ∩ R).card) with hd
  have hpathK : (4 : K) * (B + 1) ≤ 3 * k + 3 * d + 5 := by
    rw [hB] at hpath; exact_mod_cast (by omega : 4 * (B + 1) ≤ 3 * k + 3 * d + 5)
  -- (fweight) para la arista F que realiza d
  have hcardF : (F \ R).card + d ≤ k := by
    have := Finset.card_sdiff_add_card_inter F R
    have := hk F hF
    have hFd' : d = (F ∩ R).card := hFd
    omega
  have hsplitF : ∑ v ∈ F, w v = ∑ v ∈ F ∩ R, w v + ∑ v ∈ F \ R, w v :=
    (Finset.sum_inter_add_sum_sdiff F R w).symm
  have hFR : ∑ v ∈ F ∩ R, w v ≤ ∑ v ∈ R, w v :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun v _ _ => hw0 v)
  have hFout : ∑ v ∈ F \ R, w v ≤ (F \ R).card * μ + (∑ v ∈ T, w v - B * μ) := by
    have hpt : ∀ v ∈ F \ R, w v ≤ μ + (if v ∈ T then w v - μ else 0) := by
      intro v hv
      split_ifs with hvT
      · linarith
      · have hvA : v ∈ A := by
          rcases hcov v with h | h | h
          · exact h
          · exact absurd h hvT
          · exact absurd h (Finset.mem_sdiff.mp hv).2
        have := hμout v (Finset.disjoint_left.mp hAT hvA)
        linarith
    calc ∑ v ∈ F \ R, w v ≤ ∑ v ∈ F \ R, (μ + (if v ∈ T then w v - μ else 0)) :=
          Finset.sum_le_sum hpt
      _ = (F \ R).card * μ + ∑ v ∈ (F \ R) ∩ T, (w v - μ) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (F \ R).card * μ + ∑ v ∈ T, (w v - μ) := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v => w v - μ)
            (Finset.inter_subset_right (s₁ := F \ R) (s₂ := T))
            (fun v hv _ => by have := hμT v hv; linarith)
          linarith
      _ = (F \ R).card * μ + (∑ v ∈ T, w v - B * μ) := by
          rw [Finset.sum_sub_distrib]; simp [hTc]
  have hcardFK : ((F \ R).card : K) ≤ k - d := by
    have : ((F \ R).card : K) + d ≤ k := by exact_mod_cast hcardF
    linarith
  have hfw : (1 : K) ≤ (k - d) * μ + (∑ v ∈ T, w v - B * μ) + ∑ v ∈ R, w v := by
    have h1 := hw1 F hF
    have h2 : ((F \ R).card : K) * μ ≤ (k - d) * μ := mul_le_mul_of_nonneg_right hcardFK hμ0
    linarith
  exact ⟨d, μ, ∑ v ∈ A, w v, ∑ v ∈ T, w v, ∑ v ∈ R, w v, hdk, hμ0, hkμ, hwA1, hwAk, hwT,
    hwR0, hzsplit, hfw, by rw [hB] at hpath; omega⟩

/-- **Teorema `frac`, cota (F).** -/
theorem frac_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype V] (H : Finset (Finset V)) (k : ℕ) (hne : H.Nonempty)
    (hE : ∀ E ∈ H, E.Nonempty) (hk : RankLE H k) (hP7 : P7 H)
    (w : V → K) (hw : IsFracCover H w) :
    (tau H : K) ≤ k * (4 * (∑ v, w v) - 1) / 8 + 9 / 8 := by
  have ht1 : 1 ≤ tau H := one_le_tau hne hE
  obtain ⟨E0, hE0⟩ := hne
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt ((Finset.card_pos.mpr (hE E0 hE0)).trans_le (hk E0 hE0))
  have hkK : (1 : K) ≤ k := by exact_mod_cast hk1
  have hz1 : 1 ≤ ∑ v, w v := (hw.2 E0 hE0).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hw.1 v))
  obtain ⟨B, hB⟩ : ∃ B, tau H = B + 1 := ⟨tau H - 1, by omega⟩
  rw [hB]
  push_cast
  rcases Nat.eq_zero_or_pos B with hB0 | hBpos
  · -- caso B = 0
    subst hB0
    have : (0 : K) ≤ k * (4 * (∑ v, w v) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    norm_num
    linarith
  obtain ⟨d, μ, wA, wT, wR, hdk, hμ0, hkμ, hwA1, hwAk, hwT, hwR0, hzsplit, hfw, hpath⟩ :=
    frac_core H k hE hk hP7 w hw B hB hBpos
  rw [hzsplit]
  by_cases hcase : 4 * B < 3 * k
  · -- B < 3k/4: basta z ≥ 1 + B/k
    have hBK : (4 : K) * B + 1 ≤ 3 * k := by exact_mod_cast (show 4 * B + 1 ≤ 3 * k by omega)
    have p1 : (k : K) * 1 ≤ k * wA := mul_le_mul_of_nonneg_left hwA1 (by linarith)
    have p2 : (k : K) * (B * μ) ≤ k * wT := mul_le_mul_of_nonneg_left hwT (by linarith)
    have p3 : (0 : K) ≤ k * wR := mul_nonneg (by linarith) hwR0
    have p4 : (B : K) * 1 ≤ B * (k * μ) := mul_le_mul_of_nonneg_left hkμ (by positivity)
    nlinarith
  · -- B ≥ 3k/4: (a) da 3d ≤ 4(kz − k − B) y (fpath) concluye
    push Not at hcase
    have hBK : (3 : K) * k ≤ 4 * B := by exact_mod_cast hcase
    have hpathK : (4 : K) * (B + 1) ≤ 3 * k + 3 * d + 5 := by exact_mod_cast hpath
    have hd0 : (0 : K) ≤ d := by positivity
    have hX : (0 : K) ≤ (wT - B * μ) + wR := by linarith
    have q1 : (d : K) * 1 ≤ d * (k * μ) := mul_le_mul_of_nonneg_left hkμ hd0
    have q2 : (k : K) * 1 ≤ k * ((k - d) * μ + (wT - B * μ) + wR) :=
      mul_le_mul_of_nonneg_left hfw (by linarith)
    have q3 : (0 : K) ≤ (4 * B - 3 * k) * (k * μ - 1) := mul_nonneg (by linarith) (by linarith)
    have q4 : (0 : K) ≤ k * ((wT - B * μ) + wR) := mul_nonneg (by linarith) hX
    have q5 : (0 : K) ≤ k * (wA - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- **Teorema `frac`, cota (F⁺), primera rama** (`z ≤ 2`; la condición `1 ≤ z` del
manuscrito se cumple siempre): `t ≤ ((6k+5)(z−1)+3)/(4z−1)`. -/
theorem frac_plus_le_two {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype V] (H : Finset (Finset V)) (k : ℕ) (hne : H.Nonempty)
    (hE : ∀ E ∈ H, E.Nonempty) (hk : RankLE H k) (hP7 : P7 H)
    (w : V → K) (hw : IsFracCover H w) (hz2 : ∑ v, w v ≤ 2) :
    (tau H : K) ≤ ((6 * k + 5) * (∑ v, w v - 1) + 3) / (4 * (∑ v, w v) - 1) := by
  have ht1 : 1 ≤ tau H := one_le_tau hne hE
  obtain ⟨E0, hE0⟩ := hne
  have hk0 : (0 : K) ≤ k := by positivity
  have hz1 : 1 ≤ ∑ v, w v := (hw.2 E0 hE0).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hw.1 v))
  rw [le_div_iff₀ (by linarith)]
  obtain ⟨B, hB⟩ : ∃ B, tau H = B + 1 := ⟨tau H - 1, by omega⟩
  rw [hB]
  push_cast
  rcases Nat.eq_zero_or_pos B with hB0 | hBpos
  · subst hB0
    have : (0 : K) ≤ (6 * k + 1) * (∑ v, w v - 1) := mul_nonneg (by linarith) (by linarith)
    norm_num
    nlinarith
  obtain ⟨d, μ, wA, wT, wR, hdk, hμ0, hkμ, hwA1, hwAk, hwT, hwR0, hzsplit, hfw, hpath⟩ :=
    frac_core H k hE hk hP7 w hw B hB hBpos
  rw [hzsplit] at hz2 ⊢
  have hμpos : 0 < μ := by
    rcases hμ0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hkμ; linarith
  have hpathK : (4 : K) * (B + 1) ≤ 3 * k + 3 * d + 5 := by exact_mod_cast hpath
  -- u = z − 1, m = k − d − B
  have hmμ : 1 - (wA + wT + wR - 1) ≤ ((k : K) - d - B) * μ := by nlinarith
  have hm : (0 : K) ≤ (k : K) - d - B := by
    by_contra hneg
    push Not at hneg
    have : ((k : K) - d - B) * μ < 0 := mul_neg_of_neg_of_pos hneg hμpos
    linarith
  have hBu : (B : K) * μ ≤ wA + wT + wR - 1 := by linarith
  have r1 : ((k : K) - d - B) * (B * μ) ≤ ((k : K) - d - B) * (wA + wT + wR - 1) :=
    mul_le_mul_of_nonneg_left hBu hm
  have r2 : (B : K) * (1 - (wA + wT + wR - 1)) ≤ B * (((k : K) - d - B) * μ) :=
    mul_le_mul_of_nonneg_left hmμ (by positivity)
  have r3 : (4 : K) * (B + 1) * (wA + wT + wR - 1) ≤ (3 * k + 3 * d + 5) * (wA + wT + wR - 1) :=
    mul_le_mul_of_nonneg_right hpathK (by linarith)
  nlinarith

/-- **Teorema `frac`, cota (F⁺), segunda rama** (`z ≥ 2`): `t ≤ (3kz + 8)/7`. -/
theorem frac_plus_ge_two {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype V] (H : Finset (Finset V)) (k : ℕ) (hne : H.Nonempty)
    (hE : ∀ E ∈ H, E.Nonempty) (hk : RankLE H k) (hP7 : P7 H)
    (w : V → K) (hw : IsFracCover H w) (hz2 : 2 ≤ ∑ v, w v) :
    (tau H : K) ≤ (3 * k * (∑ v, w v) + 8) / 7 := by
  have ht1 : 1 ≤ tau H := one_le_tau hne hE
  have hk0 : (0 : K) ≤ k := by positivity
  rw [le_div_iff₀ (by norm_num)]
  obtain ⟨B, hB⟩ : ∃ B, tau H = B + 1 := ⟨tau H - 1, by omega⟩
  rw [hB]
  push_cast
  rcases Nat.eq_zero_or_pos B with hB0 | hBpos
  · subst hB0
    have : (0 : K) ≤ k * ∑ v, w v := mul_nonneg hk0 (by linarith)
    norm_num
    nlinarith
  obtain ⟨d, μ, wA, wT, wR, hdk, hμ0, hkμ, hwA1, hwAk, hwT, hwR0, hzsplit, hfw, hpath⟩ :=
    frac_core H k hE hk hP7 w hw B hB hBpos
  rw [hzsplit] at hz2 ⊢
  have hpathK : (4 : K) * (B + 1) ≤ 3 * k + 3 * d + 5 := by exact_mod_cast hpath
  -- (c): d + B ≤ k (z − 1)
  have hc : (d : K) + B ≤ k * (wA + wT + wR - 1) := by
    by_cases hm : (0 : K) ≤ (k : K) - d - B
    · have : (0 : K) ≤ k * (wA + wT + wR - 2) := mul_nonneg hk0 (by linarith)
      nlinarith
    · push Not at hm
      have h1 : ((k : K) - d - B) * (k * μ) ≤ ((k : K) - d - B) * 1 :=
        mul_le_mul_of_nonpos_left hkμ hm.le
      have h2 : (k : K) * 1 ≤ k * (((k : K) - d) * μ + (wT - B * μ) + wR) :=
        mul_le_mul_of_nonneg_left hfw hk0
      have h3 : (k : K) * (wT + wR) ≤ k * (wA + wT + wR - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hk0
      nlinarith
  nlinarith

/-- **Corolario `cor`, primera afirmación.** Si `t ≥ (3/4 + ε)k` con `k ≥ 1`, todo
cubrimiento fraccionario (en particular uno óptimo, de peso `τ*`) pesa al menos
`7/4 + 2ε − 9/(4k)`. -/
theorem frac_cor {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype V] (H : Finset (Finset V)) (k : ℕ) (hk1 : 1 ≤ k) (hne : H.Nonempty)
    (hE : ∀ E ∈ H, E.Nonempty) (hk : RankLE H k) (hP7 : P7 H)
    (w : V → K) (hw : IsFracCover H w) (ε : K) (ht : (3 / 4 + ε) * k ≤ tau H) :
    7 / 4 + 2 * ε - 9 / (4 * k) ≤ ∑ v, w v := by
  have hF := frac_bound H k hne hE hk hP7 w hw
  have hkK : (1 : K) ≤ k := by exact_mod_cast hk1
  have hkpos : (0 : K) < k := by linarith
  have h : 7 / 4 + 2 * ε - ∑ v, w v ≤ 9 / (4 * k) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

end Erdos644
