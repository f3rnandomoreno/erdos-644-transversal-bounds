/-
Erdős 644 · Teorema `main` de cores.tex (§1, prueba en §3), caso `Z = ∅` (`s = 0`).

Enunciado del manuscrito (con `s = 0`): si `|E ∩ R| ≤ d` para toda arista y `d ≤ a`,
entonces `t ≤ θ + 5/4` con `θ = 3a/4 + c/2 + 3d/4`; y si `a ± d` son múltiplos de 4,
`t ≤ ⌈θ⌉`. En enteros: `4t ≤ 3a + 2c + 3d + 5`, y `4t ≤ 3a + 2c + 3d + 3` en el caso
divisible (pues `t ≤ ⌈θ⌉ ⇔ t < θ + 1`).

Generalización inocua: se pide `|A| ≤ a` y `|T| ≤ B + c` en lugar de igualdades, y que
`A, T, R` cubran `V` (sin exigir disjunción). Esto evita la reducción por relleno a
familias uniformes en la prueba de (F).
-/
import Erdos644.Local

set_option linter.unusedSectionVars false
set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

/-- Asignación entera de la §3 (caso `s = 0`, `h = d`): si `4B ≥ 3a + 2c + 3d + 2`
(es decir `B + 1 > θ + 5/4`) hay tamaños `a₀,…,a₃` con suma `a` que cumplen `(cap)`. -/
theorem allocation (a c d B : ℕ) (hd : d ≤ a)
    (hB : 3 * a + 2 * c + 3 * d + 2 ≤ 4 * B ∨
      (4 ∣ a + d ∧ 4 ∣ a - d ∧ 3 * a + 2 * c + 3 * d ≤ 4 * B)) :
    ∃ a0 a1 a2 a3 m1 m2 m3 : ℕ, a0 + a1 + a2 + a3 = a ∧
      a0 + a1 ≤ m1 ∧ a2 + a3 + d ≤ m1 ∧
      a0 + a2 ≤ m2 ∧ a1 + a3 ≤ m2 ∧
      a0 + a3 + d ≤ m3 ∧ a1 + a2 + d ≤ m3 ∧
      m1 ≤ B ∧ m2 ≤ B ∧ m3 ≤ B ∧ c + m1 + m2 + m3 ≤ 2 * B := by
  by_cases ha : a % 2 = 0
  · refine ⟨min (2 * ((a + d + 2) / 4)) a / 2,
      min (2 * ((a + d + 2) / 4)) a - min (2 * ((a + d + 2) / 4)) a / 2,
      (a - min (2 * ((a + d + 2) / 4)) a) / 2,
      a - min (2 * ((a + d + 2) / 4)) a - (a - min (2 * ((a + d + 2) / 4)) a) / 2,
      max (min (2 * ((a + d + 2) / 4)) a)
        (a - min (2 * ((a + d + 2) / 4)) a + d),
      max (min (2 * ((a + d + 2) / 4)) a / 2 + (a - min (2 * ((a + d + 2) / 4)) a) / 2)
        (min (2 * ((a + d + 2) / 4)) a - min (2 * ((a + d + 2) / 4)) a / 2 +
          (a - min (2 * ((a + d + 2) / 4)) a - (a - min (2 * ((a + d + 2) / 4)) a) / 2)),
      max (min (2 * ((a + d + 2) / 4)) a / 2 +
          (a - min (2 * ((a + d + 2) / 4)) a - (a - min (2 * ((a + d + 2) / 4)) a) / 2))
        (min (2 * ((a + d + 2) / 4)) a - min (2 * ((a + d + 2) / 4)) a / 2 +
          (a - min (2 * ((a + d + 2) / 4)) a) / 2) + d, ?_⟩
    omega
  · refine ⟨(a + d) / 2 / 2, (a + d) / 2 - (a + d) / 2 / 2,
      (a - (a + d) / 2) / 2, a - (a + d) / 2 - (a - (a + d) / 2) / 2,
      max ((a + d) / 2) (a - (a + d) / 2 + d),
      max ((a + d) / 2 / 2 + (a - (a + d) / 2) / 2)
        ((a + d) / 2 - (a + d) / 2 / 2 + (a - (a + d) / 2 - (a - (a + d) / 2) / 2)),
      max ((a + d) / 2 / 2 + (a - (a + d) / 2 - (a - (a + d) / 2) / 2))
        ((a + d) / 2 - (a + d) / 2 / 2 + (a - (a + d) / 2) / 2) + d, ?_⟩
    omega

/-- Reparto de un conjunto en dos piezas de capacidades dadas. -/
theorem split2 (s : Finset V) (c1 c2 : ℕ) (h : s.card ≤ c1 + c2) :
    ∃ s1 s2 : Finset V, s ⊆ s1 ∪ s2 ∧ s1.card ≤ c1 ∧ s2.card ≤ c2 := by
  by_cases hc : s.card ≤ c1
  · exact ⟨s, ∅, by simp, hc, by simp⟩
  · obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (show c1 ≤ s.card by omega)
    refine ⟨t, s \ t, ?_, htc.le, ?_⟩
    · intro x hx
      by_cases hxt : x ∈ t <;> simp [hxt, hx]
    · rw [Finset.card_sdiff_of_subset ht]; omega

theorem split3 (s : Finset V) (c1 c2 c3 : ℕ) (h : s.card ≤ c1 + c2 + c3) :
    ∃ s1 s2 s3 : Finset V, s ⊆ s1 ∪ s2 ∪ s3 ∧ s1.card ≤ c1 ∧ s2.card ≤ c2 ∧
      s3.card ≤ c3 := by
  obtain ⟨u, s3, hu, hu1, h3⟩ := split2 s (c1 + c2) c3 h
  obtain ⟨s1, s2, h12, h1, h2⟩ := split2 u c1 c2 hu1
  refine ⟨s1, s2, s3, ?_, h1, h2, h3⟩
  intro x hx
  have := hu hx
  simp only [Finset.mem_union] at this ⊢
  rcases this with h | h
  · have := h12 h; simp only [Finset.mem_union] at this; tauto
  · exact Or.inr h

theorem split4 (s : Finset V) (c1 c2 c3 c4 : ℕ) (h : s.card ≤ c1 + c2 + c3 + c4) :
    ∃ s1 s2 s3 s4 : Finset V, s ⊆ s1 ∪ s2 ∪ s3 ∪ s4 ∧ s1.card ≤ c1 ∧ s2.card ≤ c2 ∧
      s3.card ≤ c3 ∧ s4.card ≤ c4 := by
  obtain ⟨u, s4, hu, hu1, h4⟩ := split2 s (c1 + c2 + c3) c4 h
  obtain ⟨s1, s2, s3, h123, h1, h2, h3⟩ := split3 u c1 c2 c3 hu1
  refine ⟨s1, s2, s3, s4, ?_, h1, h2, h3, h4⟩
  intro x hx
  have := hu hx
  simp only [Finset.mem_union] at this ⊢
  rcases this with h | h
  · have := h123 h; simp only [Finset.mem_union] at this; tauto
  · exact Or.inr h

theorem card_union3_le (X Y Z : Finset V) : (X ∪ Y ∪ Z).card ≤ X.card + Y.card + Z.card := by
  have h1 := Finset.card_union_le (X ∪ Y) Z
  have h2 := Finset.card_union_le X Y
  omega

/-- **Teorema `main`**, forma generalizada (con `Z` y coste `s` de prohibición): si
`|E ∩ R| ≤ d` para toda arista y `d + s ≤ a`, entonces `4t ≤ 3a + 2c + 3(d+s) + 5`, y
`4t ≤ 3a + 2c + 3(d+s) + 3` si `4 ∣ a ± (d+s)`. -/
theorem anchored_bound_gen (H : Finset (Finset V)) (hP7 : P7 H)
    (A : Finset V) (hA : A ∈ H) (T R Z : Finset V)
    (hcov : ∀ E ∈ H, ∀ v ∈ E, v ∈ A ∨ v ∈ T ∨ v ∈ R ∨ v ∈ Z)
    (k : ℕ) (hZk : ∀ E ∈ H, (E ∩ Z).card ≤ k) (s : ℕ) (hforbid : ForbidCost H Z k s)
    (a c d : ℕ)
    (ha : A.card ≤ a) (hT : T.card ≤ tau H - 1 + c)
    (hR : ∀ E ∈ H, (E ∩ R).card ≤ d) (hdsa : d + s ≤ a) :
    4 * tau H ≤ 3 * a + 2 * c + 3 * (d + s) + 5 ∧
      (4 ∣ a + (d + s) → 4 ∣ a - (d + s) → 4 * tau H ≤ 3 * a + 2 * c + 3 * (d + s) + 3) := by
  -- Núcleo: si `B + 1 = τ` y `B` es grande, hay particiones admisibles y se contradice
  -- la Proposición `local`.
  have key : ∀ B : ℕ, B + 1 = tau H →
      (3 * a + 2 * c + 3 * (d + s) + 2 ≤ 4 * B ∨
        (4 ∣ a + (d + s) ∧ 4 ∣ a - (d + s) ∧ 3 * a + 2 * c + 3 * (d + s) ≤ 4 * B)) → False := by
    intro B hBt hB
    obtain ⟨a0, a1, a2, a3, m1, m2, m3, hsum, h1, h2, h3, h4, h5, h6, hm1, hm2, hm3, hcap⟩ :=
      allocation a c (d + s) B hdsa hB
    obtain ⟨A0, A1, A2, A3, hAcov, hA0, hA1, hA2, hA3⟩ :=
      split4 A a0 a1 a2 a3 (by omega)
    obtain ⟨T1, T2, T3, hTcov, hT1, hT2, hT3⟩ :=
      split3 T (B - m1) (B - m2) (B - m3) (by omega)
    have hBlt : B < tau H := by omega
    have c01 : (A0 ∪ A1 ∪ T1).card ≤ B := (card_union3_le _ _ _).trans (by omega)
    have c02 : (A0 ∪ A2 ∪ T2).card ≤ B := (card_union3_le _ _ _).trans (by omega)
    have c13 : (A1 ∪ A3 ∪ T2).card ≤ B := (card_union3_le _ _ _).trans (by omega)
    have c03 : (A0 ∪ A3 ∪ T3).card + (d + s) ≤ B := by
      have := card_union3_le A0 A3 T3; omega
    have c12 : (A1 ∪ A2 ∪ T3).card + (d + s) ≤ B := by
      have := card_union3_le A1 A2 T3; omega
    have c23 : (A2 ∪ A3 ∪ T1).card + (d + s) ≤ B := by
      have := card_union3_le A2 A3 T1; omega
    rcases local_prop H hP7 B hBlt A hA T R Z hcov k hZk s hforbid d A0 A1 A2 A3 T1 T2 T3
      hAcov hTcov c01 c02 c13 c03 c12 c23 with h | h | h
    · obtain ⟨E, hE, hdis⟩ := exists_reply (H := H) (S := A0 ∪ A1 ∪ T1) (by omega)
      exact absurd (h E hE hdis) (not_lt.mpr (hR E hE))
    · obtain ⟨E, hE, hdis⟩ := exists_reply (H := H) (S := A0 ∪ A2 ∪ T2) (by omega)
      exact absurd (h E hE hdis) (not_lt.mpr (hR E hE))
    · obtain ⟨E, hE, hdis⟩ := exists_reply (H := H) (S := A1 ∪ A3 ∪ T2) (by omega)
      exact absurd (h E hE hdis) (not_lt.mpr (hR E hE))
  refine ⟨?_, fun h1 h2 => ?_⟩
  · by_contra hcon
    exact key (tau H - 1) (by omega) (Or.inl (by omega))
  · by_contra hcon
    exact key (tau H - 1) (by omega) (Or.inr ⟨h1, h2, by omega⟩)

/-- Caso `Z = ∅` (`s = 0`) de `anchored_bound_gen`, con cobertura de todo `V`. -/
theorem anchored_bound_gen0 (H : Finset (Finset V)) (hP7 : P7 H)
    (A : Finset V) (hA : A ∈ H) (T R : Finset V)
    (hcov : ∀ v, v ∈ A ∨ v ∈ T ∨ v ∈ R) (a c d : ℕ)
    (ha : A.card ≤ a) (hT : T.card ≤ tau H - 1 + c)
    (hR : ∀ E ∈ H, (E ∩ R).card ≤ d) (hda : d ≤ a) :
    4 * tau H ≤ 3 * a + 2 * c + 3 * d + 5 ∧
      (4 ∣ a + d → 4 ∣ a - d → 4 * tau H ≤ 3 * a + 2 * c + 3 * d + 3) := by
  have := anchored_bound_gen H hP7 A hA T R ∅
    (fun _ _ v _ => by rcases hcov v with h | h | h <;> simp [h]) 0 (by simp) 0
    (forbidCost_empty H 0) a c d ha hT hR (by omega)
  simpa using this

/-- **Teorema `main`** (caso `Z = ∅`, luego `s = 0`), con las hipótesis literales del
manuscrito: `V = A ⊔ T ⊔ R`, `|A| = a`, `|T| = B + c`, `|E ∩ R| ≤ d` y `d + s ≤ a`.
Conclusión `t ≤ θ + 5/4` en ℚ, con `θ = 3a/4 + c/2 + 3d/4`, y `t ≤ ⌈θ⌉` si `4 ∣ a ± d`. -/
theorem anchored_bound (H : Finset (Finset V)) (hP7 : P7 H)
    (A : Finset V) (hA : A ∈ H) (T R : Finset V) (hAT : Disjoint A T) (hAR : Disjoint A R)
    (hTR : Disjoint T R) (hcov : ∀ v, v ∈ A ∨ v ∈ T ∨ v ∈ R) (a c d : ℕ)
    (ha : A.card = a) (hT : T.card = tau H - 1 + c)
    (hR : ∀ E ∈ H, (E ∩ R).card ≤ d) (hda : d + 0 ≤ a) :
    (tau H : ℚ) ≤ (3 * a / 4 + c / 2 + 3 * d / 4) + 5 / 4 ∧
      (4 ∣ a + d → 4 ∣ a - d →
        (tau H : ℤ) ≤ ⌈(3 * a / 4 + c / 2 + 3 * d / 4 : ℚ)⌉) := by
  obtain ⟨h1, h2⟩ := anchored_bound_gen0 H hP7 A hA T R hcov a c d ha.le hT.le hR (by omega)
  refine ⟨?_, fun hd1 hd2 => ?_⟩
  · have : ((4 * tau H : ℕ) : ℚ) ≤ ((3 * a + 2 * c + 3 * d + 5 : ℕ) : ℚ) := by exact_mod_cast h1
    push_cast at this
    linarith
  · have h3 := h2 hd1 hd2
    -- `t ≤ ⌈θ⌉ ⇔ t < θ + 1`
    rw [Int.le_ceil_iff]
    have : ((4 * tau H : ℕ) : ℚ) ≤ ((3 * a + 2 * c + 3 * d + 3 : ℕ) : ℚ) := by exact_mod_cast h3
    push_cast at this ⊢
    linarith

end Erdos644
