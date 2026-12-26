import Erdos644.Defs

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos644

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Siete aristas `E i` y a cada vértice un conjunto de posiciones `lin v` que su arista debe evitar. Si
dos cualesquiera de esos conjuntos se cortan, no hay `P₇`. -/
theorem no_P7_de_posiciones (H : Finset (Finset V)) (E : Fin 7 → Finset V) (hE : ∀ i, E i ∈ H)
    (lin : V → Finset (Fin 7)) (corta : ∀ x y, ∃ i, i ∈ lin x ∧ i ∈ lin y)
    (evita : ∀ i, ∀ v ∈ E i, i ∉ lin v) : ¬ P7 H := by
  intro h
  obtain ⟨Z, hZ, tr⟩ := h (Finset.univ.image E)
    (fun F hF => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hF
      exact hE i)
    (Finset.card_image_le.trans (by simp))
  have T : ∀ i, ∃ z ∈ Z, z ∈ E i := fun i =>
    tr (E i) (Finset.mem_image_of_mem E (Finset.mem_univ i))
  obtain ⟨x, hx, -⟩ := T 0
  have dos : ∃ y, ∀ z ∈ Z, z = x ∨ z = y := by
    by_cases h1 : ∃ y ∈ Z, y ≠ x
    · obtain ⟨y, hy, ne⟩ := h1
      refine ⟨y, fun z hz => ?_⟩
      by_contra hh
      simp only [not_or] at hh
      have : 2 < Z.card := Finset.two_lt_card.mpr
        ⟨x, hx, y, hy, z, hz, ne.symm, fun e => hh.1 e.symm, fun e => hh.2 e.symm⟩
      omega
    · push Not at h1
      exact ⟨x, fun z hz => Or.inl (h1 z hz)⟩
  obtain ⟨y, hy⟩ := dos
  obtain ⟨i, ix, iy⟩ := corta x y
  obtain ⟨z, hz, zE⟩ := T i
  rcases hy z hz with rfl | rfl
  · exact evita i z zE ix
  · exact evita i z zE iy

/-- Las siete rectas de Fano usadas. -/
def rectas039 : Finset (Finset (Fin 7)) :=
  {{2, 4, 6}, {3, 4, 5}, {0, 2, 5}, {0, 3, 6}, {1, 5, 6}, {0, 1, 4}, {1, 2, 3}}

theorem rectas039_cortan : ∀ a ∈ rectas039, ∀ b ∈ rectas039, ∃ i, i ∈ a ∧ i ∈ b := by decide +kernel

/-- **Núcleo del criterio:** con la arista pura `A` ya elegida y `u = |A ∩ B|`. -/
theorem traza_nucleo (H : Finset (Finset V)) (X A B : Finset V) (k e s c m u : ℕ)
    (hX : X.card = k + e + s)
    (pura : ∀ F ⊆ X, F.card ≤ s → ∃ E ∈ H, E ⊆ X ∧ Disjoint E F)
    (htau : c < tau H) (hA : A ∈ H) (hAX : A ⊆ X) (hAk : A.card = k) (hB : B ∈ H)
    (hm : (B ∩ X).card = m) (hu : (A ∩ B).card = u)
    (hds : k / 2 + 1 ≤ s) (hdc : k / 2 + 1 ≤ c) (h1 : u ≤ c)
    (h2 : m + 2 * (k / 2 + 1) ≤ u + c + s) (h3 : 2 * u + (k / 2 + 1) + e ≤ m + c)
    (h4 : u + e + 2 * (k / 2 + 1) ≤ 2 * c) : ¬ P7 H := by
  obtain ⟨T, hT⟩ : ∃ T, T = B ∩ X := ⟨_, rfl⟩
  have TX : T ⊆ X := by rw [hT]; exact Finset.inter_subset_right
  have hTm : T.card = m := by rw [hT]; exact hm
  have AT : (A ∩ T).card = u := by
    have : A ∩ T = A ∩ B := by
      rw [hT]
      ext v
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hAX h.1⟩⟩
    rw [this, hu]
  have AnT : (A \ T).card + u = k := by
    have := Finset.card_sdiff_add_card_inter A T
    omega
  have TnA : (T \ A).card + u = m := by
    have := Finset.card_sdiff_add_card_inter T A
    rw [Finset.inter_comm] at this
    omega
  obtain ⟨O, hO⟩ : ∃ O, O = X \ (A ∪ T) := ⟨_, rfl⟩
  have Oc : O.card + k + m = k + e + s + u := by
    have h5 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hAX TX)
    have h6 := Finset.card_union_add_card_inter A T
    rw [← hO, hX] at h5
    omega
  -- las partes
  obtain ⟨P1, P1s, P1c⟩ := Finset.exists_subset_card_eq (s := A ∩ T) (n := (u + 1) / 2) (by omega)
  obtain ⟨Q1, Q1s, Q1c⟩ := Finset.exists_subset_card_eq (s := A \ T) (n := (k - u) / 2) (by omega)
  obtain ⟨p, hp⟩ : ∃ p, p = (k / 2 + 1) + m - (u + c) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = u + O.card - c := ⟨_, rfl⟩
  obtain ⟨R1, R1s, R1c⟩ := Finset.exists_subset_card_eq (s := T \ A) (n := p) (by omega)
  obtain ⟨S1, S1s, S1c⟩ := Finset.exists_subset_card_eq (s := O) (n := q) (by omega)
  obtain ⟨P2, hP2⟩ : ∃ P2, P2 = (A ∩ T) \ P1 := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q2, Q2 = (A \ T) \ Q1 := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R2, R2 = (T \ A) \ R1 := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2, S2 = O \ S1 := ⟨_, rfl⟩
  have P2c : P2.card + (u + 1) / 2 = u := by
    have := Finset.card_sdiff_add_card_eq_card P1s
    rw [← hP2, P1c, AT] at this
    exact this
  have Q2c : Q2.card + (k - u) / 2 = k - u := by
    have := Finset.card_sdiff_add_card_eq_card Q1s
    rw [← hQ2, Q1c] at this
    omega
  have R2c : R2.card + p + u = m := by
    have := Finset.card_sdiff_add_card_eq_card R1s
    rw [← hR2, R1c] at this
    omega
  have S2c : S2.card + q = O.card := by
    have := Finset.card_sdiff_add_card_eq_card S1s
    rw [← hS2, S1c] at this
    exact this
  have pq : p + q + (k / 2 + 1) ≤ s := by omega
  have card3 : ∀ a b d : Finset V, (a ∪ b ∪ d).card ≤ a.card + b.card + d.card := fun a b d =>
    (Finset.card_union_le _ _).trans (by have := Finset.card_union_le a b; omega)
  -- inclusiones en `X`
  have P1X : P1 ⊆ X := P1s.trans (Finset.inter_subset_left.trans hAX)
  have P2X : P2 ⊆ X := by
    rw [hP2]; exact Finset.sdiff_subset.trans (Finset.inter_subset_left.trans hAX)
  have Q1X : Q1 ⊆ X := Q1s.trans (Finset.sdiff_subset.trans hAX)
  have Q2X : Q2 ⊆ X := by rw [hQ2]; exact Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hAX)
  have R1X : R1 ⊆ X := R1s.trans (Finset.sdiff_subset.trans TX)
  have S1X : S1 ⊆ X := S1s.trans (by rw [hO]; exact Finset.sdiff_subset)
  -- las siete aristas
  obtain ⟨E2, E2H, E2X, E2d⟩ := pura (P1 ∪ Q1 ∪ (R1 ∪ S1))
    (Finset.union_subset (Finset.union_subset P1X Q1X) (Finset.union_subset R1X S1X))
    ((card3 _ _ _).trans (by have := Finset.card_union_le R1 S1; omega))
  obtain ⟨E3, E3H, E3X, E3d⟩ := pura (P2 ∪ Q2 ∪ (R1 ∪ S1))
    (Finset.union_subset (Finset.union_subset P2X Q2X) (Finset.union_subset R1X S1X))
    ((card3 _ _ _).trans (by have := Finset.card_union_le R1 S1; omega))
  obtain ⟨E4, E4H, E4d⟩ := exists_reply (H := H) (S := P1 ∪ P2 ∪ S2)
    (lt_of_le_of_lt ((card3 _ _ _).trans (by omega : P1.card + P2.card + S2.card ≤ c)) htau)
  obtain ⟨E5, E5H, E5d⟩ := exists_reply (H := H) (S := P2 ∪ Q1 ∪ R2)
    (lt_of_le_of_lt ((card3 _ _ _).trans (by omega : P2.card + Q1.card + R2.card ≤ c)) htau)
  obtain ⟨E6, E6H, E6d⟩ := exists_reply (H := H) (S := P1 ∪ Q2 ∪ R2)
    (lt_of_le_of_lt ((card3 _ _ _).trans (by omega : P1.card + Q2.card + R2.card ≤ c)) htau)
  obtain ⟨lin, hlin⟩ : ∃ lin : V → Finset (Fin 7), lin = fun v =>
      if v ∈ P1 then {2, 4, 6} else if v ∈ P2 then {3, 4, 5} else if v ∈ Q1 then {0, 2, 5}
      else if v ∈ Q2 then {0, 3, 6} else if v ∈ R2 then {1, 5, 6} else if v ∈ S2 then {0, 1, 4}
      else {1, 2, 3} := ⟨_, rfl⟩
  have linm : ∀ v, lin v ∈ rectas039 := fun v => by
    rw [hlin]
    dsimp only
    split_ifs <;> simp [rectas039]
  obtain ⟨F, hF⟩ : ∃ F : Fin 7 → Finset V, F = ![Q1 ∪ Q2 ∪ S2, Aᶜ, P1 ∪ Q1 ∪ (R1 ∪ S1) ∪ Xᶜ,
      P2 ∪ Q2 ∪ (R1 ∪ S1) ∪ Xᶜ, P1 ∪ P2 ∪ S2, P2 ∪ Q1 ∪ R2, P1 ∪ Q2 ∪ R2] := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E : Fin 7 → Finset V, E = ![B, A, E2, E3, E4, E5, E6] := ⟨_, rfl⟩
  have EH : ∀ i, E i ∈ H := fun i => by
    rw [hEd]
    fin_cases i <;> assumption
  -- `B` evita los puntos de `X ∖ T`
  have Bfuera : ∀ v ∈ X, v ∉ T → v ∉ B := fun v hv hn hb => hn (by
    rw [hT]; exact Finset.mem_inter.mpr ⟨hb, hv⟩)
  have Bd : Disjoint B (Q1 ∪ Q2 ∪ S2) := by
    refine Finset.disjoint_right.mpr fun v hv => ?_
    rcases Finset.mem_union.mp hv with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Bfuera v (Q1X h) (Finset.mem_sdiff.mp (Q1s h)).2
      · exact Bfuera v (Q2X h) (by
          rw [hQ2] at h
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2)
    · rw [hS2, hO] at h
      have h' := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1
      exact Bfuera v h'.1 (fun ht => h'.2 (Finset.mem_union_right _ ht))
  have fuera : ∀ E' : Finset V, E' ⊆ X → ∀ G, Disjoint E' G → Disjoint E' (G ∪ Xᶜ) := by
    intro E' h G hG
    refine Finset.disjoint_union_right.mpr ⟨hG, Finset.disjoint_left.mpr fun v hv hc => ?_⟩
    exact Finset.mem_compl.mp hc (h hv)
  have dis : ∀ i, Disjoint (E i) (F i) := fun i => by
    rw [hEd, hF]
    fin_cases i
    · exact Bd
    · exact disjoint_compl_right
    · exact fuera E2 E2X _ E2d
    · exact fuera E3 E3X _ E3d
    · exact E4d
    · exact E5d
    · exact E6d
  have mem : ∀ v, ∀ i ∈ lin v, v ∈ F i := by
    intro v i hi
    rw [hlin] at hi
    dsimp only at hi
    split_ifs at hi with a1 a2 a3 a4 a5 a6 <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    · rcases hi with rfl | rfl | rfl <;> simp [hF, a1]
    · rcases hi with rfl | rfl | rfl <;> simp [hF, a2]
    · rcases hi with rfl | rfl | rfl <;> simp [hF, a3]
    · rcases hi with rfl | rfl | rfl <;> simp [hF, a4]
    · rcases hi with rfl | rfl | rfl
      · have : v ∉ A := by
          rw [hR2] at a5
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp a5).1).2
        simp [hF, this]
      · simp [hF, a5]
      · simp [hF, a5]
    · rcases hi with rfl | rfl | rfl
      · simp [hF, a6]
      · have : v ∉ A := by
          rw [hS2, hO] at a6
          exact fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp a6).1).2
            (Finset.mem_union_left _ h)
        simp [hF, this]
      · simp [hF, a6]
    · have nA : v ∉ A := by
        intro h
        by_cases vT : v ∈ T
        · have : v ∈ A ∩ T := Finset.mem_inter.mpr ⟨h, vT⟩
          exact a2 (by rw [hP2]; exact Finset.mem_sdiff.mpr ⟨this, a1⟩)
        · have : v ∈ A \ T := Finset.mem_sdiff.mpr ⟨h, vT⟩
          exact a4 (by rw [hQ2]; exact Finset.mem_sdiff.mpr ⟨this, a3⟩)
      have caso : v ∈ R1 ∨ v ∈ S1 ∨ v ∉ X := by
        by_cases vX : v ∈ X
        · by_cases vT : v ∈ T
          · refine Or.inl ?_
            by_contra h
            exact a5 (by rw [hR2]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨vT, nA⟩, h⟩)
          · refine Or.inr (Or.inl ?_)
            by_contra h
            refine a6 (by
              rw [hS2]
              refine Finset.mem_sdiff.mpr ⟨?_, h⟩
              rw [hO]
              exact Finset.mem_sdiff.mpr ⟨vX, by simp [nA, vT]⟩)
        · exact Or.inr (Or.inr vX)
      rcases hi with rfl | rfl | rfl
      · simp [hF, nA]
      · rcases caso with h | h | h <;> simp [hF, h]
      · rcases caso with h | h | h <;> simp [hF, h]
  exact no_P7_de_posiciones H E EH lin
    (fun x y => rectas039_cortan _ (linm x) _ (linm y))
    (fun i v hv hi => Finset.disjoint_left.mp (dis i) hv (mem v i hi))

/-- **Criterio de una traza** (Codex 039 con el rango de arb-w2). `d = ⌊k/2⌋+1`. -/
theorem criterio_traza (H : Finset (Finset V)) (X B : Finset V) (k e s c : ℕ)
    (hX : X.card = k + e + s)
    (cubre : ∀ W ⊆ X, W.card = k + e → ∃ A ∈ H, A ⊆ W ∧ A.card = k)
    (htau : c < tau H) (hB : B ∈ H)
    (hck : c ≤ k) (hds : k / 2 + 1 ≤ s) (hdc : 2 * (k / 2 + 1) + e ≤ 2 * c)
    (hsc : e + 2 * (k / 2 + 1) ≤ s + c)
    (bajo : k / 2 + 1 + e ≤ (B ∩ X).card + c)
    (alto : (B ∩ X).card + 2 * (k / 2 + 1) ≤ s + c ∨
      ((B ∩ X).card + 4 * (k / 2 + 1) + 2 * e ≤ s + 3 * c ∧
        (B ∩ X).card + 5 * (k / 2 + 1) + 3 * e ≤ 2 * s + 3 * c)) : ¬ P7 H := by
  obtain ⟨m, hm⟩ : ∃ m, m = (B ∩ X).card := ⟨_, rfl⟩
  rw [← hm] at bajo alto
  have pura : ∀ F ⊆ X, F.card ≤ s → ∃ E ∈ H, E ⊆ X ∧ Disjoint E F := by
    intro F hF hFs
    have : k + e ≤ (X \ F).card := by
      have := Finset.card_sdiff_add_card_eq_card hF
      omega
    obtain ⟨W, hW, hWc⟩ := Finset.exists_subset_card_eq this
    obtain ⟨A, hA, AW, -⟩ := cubre W (hW.trans Finset.sdiff_subset) hWc
    exact ⟨A, hA, AW.trans (hW.trans Finset.sdiff_subset),
      Finset.disjoint_of_subset_left (AW.trans hW) Finset.sdiff_disjoint⟩
  -- se elige `W` con `|W ∩ B| = r`
  obtain ⟨r, hr⟩ : ∃ r, r = if m + 2 * (k / 2 + 1) ≤ s + c then 0
      else e + (m + 2 * (k / 2 + 1) - (s + c)) := ⟨_, rfl⟩
  have rb : r ≤ m ∧ r ≤ k + e ∧ m ≤ r + s := by
    rw [hr]; split_ifs <;> omega
  have XB : (X \ (B ∩ X)).card + m = k + e + s := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := B) (s₂ := X))
    omega
  obtain ⟨W1, W1s, W1c⟩ := Finset.exists_subset_card_eq (s := B ∩ X) (n := r) (by omega)
  obtain ⟨W2, W2s, W2c⟩ := Finset.exists_subset_card_eq (s := X \ (B ∩ X)) (n := k + e - r)
    (by omega)
  have W12 : Disjoint W1 W2 := Finset.disjoint_of_subset_left W1s
    (Finset.disjoint_of_subset_right W2s Finset.disjoint_sdiff)
  obtain ⟨A, hA, AW, Ak⟩ := cubre (W1 ∪ W2)
    (Finset.union_subset (W1s.trans Finset.inter_subset_right) (W2s.trans Finset.sdiff_subset))
    (by rw [Finset.card_union_of_disjoint W12]; omega)
  have AX : A ⊆ X := AW.trans
    (Finset.union_subset (W1s.trans Finset.inter_subset_right) (W2s.trans Finset.sdiff_subset))
  have u_le : (A ∩ B).card ≤ r := by
    rw [← W1c]
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨va, vb⟩ := Finset.mem_inter.mp hv
    rcases Finset.mem_union.mp (AW va) with h | h
    · exact h
    · exact absurd (Finset.mem_inter.mpr ⟨vb, AX va⟩) (Finset.mem_sdiff.mp (W2s h)).2
  have u_ge : r ≤ (A ∩ B).card + e := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 : (A \ B).card ≤ k + e - r := by
      rw [← W2c]
      refine Finset.card_le_card fun v hv => ?_
      obtain ⟨va, vb⟩ := Finset.mem_sdiff.mp hv
      rcases Finset.mem_union.mp (AW va) with h | h
      · exact absurd (Finset.mem_inter.mp (W1s h)).1 vb
      · exact h
    omega
  obtain ⟨u, hu⟩ : ∃ u, u = (A ∩ B).card := ⟨_, rfl⟩
  rw [← hu] at u_le u_ge
  have U : u ≤ c ∧ m + 2 * (k / 2 + 1) ≤ u + c + s ∧ 2 * u + (k / 2 + 1) + e ≤ m + c ∧
      u + e + 2 * (k / 2 + 1) ≤ 2 * c := by
    by_cases h : m + 2 * (k / 2 + 1) ≤ s + c
    · rw [if_pos h] at hr
      omega
    · rw [if_neg h] at hr
      omega
  exact traza_nucleo H X A B k e s c m u hX pura htau hA AX Ak hB hm.symm hu.symm hds
    (by omega) U.1 U.2.1 U.2.2.1 U.2.2.2

/-- **Consecuencia en el régimen F′** (arb-w2): `s = t−b−1`, `c = t−1`, `|X| = k+e+s`, `η = t − 3k/4 ≥ 3`,
`3 ≤ b ≤ e`, `e > 4η` y `k+t+2b+e−3 ≤ 9k/4`. Toda arista `B` con `d+e−c ≤ |B ∩ X| ≤ s+c−2d` fuerza el
testigo. -/
theorem criterio_traza_Fprima (H : Finset (Finset V)) (X B : Finset V) (k e b t : ℕ)
    (hX : X.card + b + 1 = k + e + t)
    (cubre : ∀ W ⊆ X, W.card = k + e → ∃ A ∈ H, A ⊆ W ∧ A.card = k)
    (htau : t ≤ tau H) (hB : B ∈ H)
    (eta : 3 * k + 12 ≤ 4 * t) (hb : 3 ≤ b) (hbe : b ≤ e) (he : 4 * t < 3 * k + e)
    (hn : 4 * (k + t + 2 * b + e) ≤ 9 * k + 12)
    (bajo : k / 2 + 1 + e + 1 ≤ (B ∩ X).card + t)
    (alto : (B ∩ X).card + 2 * (k / 2 + 1) + b + 2 ≤ 2 * t) : ¬ P7 H :=
  criterio_traza H X B k e (t - b - 1) (t - 1) (by omega) cubre (by omega) hB (by omega) (by omega)
    (by omega) (by omega) (by omega) (Or.inl (by omega))

/-- **No vacuidad:** `k = 48`, `t = 39`, `b = 3`, `e = 13`, `|X| = 96`, `|B ∩ X| = 10`. La familia del
testigo es la completa (con `τ` muy sobrado): solo prueba que las hipótesis son compatibles. -/
theorem criterio_traza_no_vacio : ∃ (H : Finset (Finset (Fin 134))) (X B : Finset (Fin 134)),
    X.card + 3 + 1 = 48 + 13 + 39 ∧
    (∀ W ⊆ X, W.card = 48 + 13 → ∃ A ∈ H, A ⊆ W ∧ A.card = 48) ∧ 39 ≤ tau H ∧ B ∈ H ∧
    48 / 2 + 1 + 13 + 1 ≤ (B ∩ X).card + 39 ∧ (B ∩ X).card + 2 * (48 / 2 + 1) + 3 + 2 ≤ 2 * 39 ∧
    ¬ P7 H := by
  obtain ⟨H, hH⟩ : ∃ H : Finset (Finset (Fin 134)), H = Finset.univ.powersetCard 48 := ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X : Finset (Fin 134), X = Finset.univ.filter (fun x => x.val < 96) := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : Finset (Fin 134), B = Finset.univ.filter (fun x => 86 ≤ x.val) := ⟨_, rfl⟩
  have Xc : X.card = 96 := by rw [hXd]; decide +kernel
  have Bc : B.card = 48 := by rw [hBd]; decide +kernel
  have BXc : (B ∩ X).card = 10 := by rw [hBd, hXd]; decide +kernel
  have memH : ∀ E : Finset (Fin 134), E.card = 48 → E ∈ H := fun E h => by
    rw [hH, Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, h⟩
  have cubre : ∀ W ⊆ X, W.card = 48 + 13 → ∃ A ∈ H, A ⊆ W ∧ A.card = 48 := by
    intro W _ hW
    obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (s := W) (n := 48) (by omega)
    exact ⟨A, memH A hAc, hA, hAc⟩
  have ht : 39 ≤ tau H := by
    refine le_csInf ?_ ?_
    · refine ⟨_, Finset.univ, fun E hE => ?_, rfl⟩
      rw [hH, Finset.mem_powersetCard] at hE
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
      exact ⟨x, Finset.mem_univ _, hx⟩
    · rintro n ⟨Z, hZ, rfl⟩
      by_contra h
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      obtain ⟨E, hE, hEc⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin 134)) \ Z) (n := 48) (by omega)
      obtain ⟨x, hxZ, hxE⟩ := hZ E (memH E hEc)
      exact (Finset.mem_sdiff.mp (hE hxE)).2 hxZ
  have bajo : 48 / 2 + 1 + 13 + 1 ≤ (B ∩ X).card + 39 := by omega
  have alto : (B ∩ X).card + 2 * (48 / 2 + 1) + 3 + 2 ≤ 2 * 39 := by omega
  refine ⟨H, X, B, by omega, cubre, ht, memH B Bc, bajo, alto, ?_⟩
  exact criterio_traza_Fprima H X B 48 13 3 39 (by omega) cubre ht (memH B Bc) (by omega) (by omega)
    (by omega) (by omega) (by omega) bajo alto

end Erdos644
