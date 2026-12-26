import Erdos644.Defs
import Erdos644.Cobertura
import Erdos644.FanoEstatico
import Erdos644.FanoCert

set_option linter.unusedSectionVars false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

/-- Rectas por cada fila `q` (tabla explícita): las tres rectas que contienen a `q`. -/
def rowLines : Fin 7 → Fin 7 × Fin 7 × Fin 7
  | 0 => (0, 1, 2)
  | 1 => (0, 3, 4)
  | 2 => (0, 5, 6)
  | 3 => (1, 3, 5)
  | 4 => (1, 4, 6)
  | 5 => (2, 3, 6)
  | 6 => (2, 4, 5)

theorem rowLines_spec : ∀ q l : Fin 7, q ∈ fanoLine l →
    l = (rowLines q).1 ∨ l = (rowLines q).2.1 ∨ l = (rowLines q).2.2 := by
  decide

/-- Las rectas por 0 (filas dada 0) son `0, 1, 2`; por 1, son `0, 3, 4`. -/
theorem fano_one : ∀ l : Fin 7, 1 ∈ fanoLine l → l = 0 ∨ l = 3 ∨ l = 4 := by decide

theorem fano_zero' : ∀ l : Fin 7, 0 ∈ fanoLine l → l = 0 ∨ l = 1 ∨ l = 2 := by decide

/-- **Certificado de Fano con dos filas dadas.** -/
theorem fano_two [Fintype V] (H : Finset (Finset V)) (p : V → V) (hp : IsProjection H p)
    (E E' : Finset V) (hE : E ∈ H) (hE' : E' ∈ H)
    (A : Fin 7 → Finset V) (hcov : ∀ v : V, ∃ l, p v ∈ A l)
    (h0 : ∀ l, l = 0 ∨ l = 1 ∨ l = 2 → Disjoint (A l) (E.image p))
    (h1 : ∀ l, l = 0 ∨ l = 3 ∨ l = 4 → Disjoint (A l) (E'.image p))
    (hload : ∀ q : Fin 7, 2 ≤ q.val →
      (A (rowLines q).1).card + (A (rowLines q).2.1).card + (A (rowLines q).2.2).card < tau H) :
    ¬ P7 H := by
  let Sq : Fin 7 → Finset V := fun q => (Finset.univ.filter (fun l => q ∈ fanoLine l)).biUnion A
  have hSq : ∀ q : Fin 7, 2 ≤ q.val → (Sq q).card < tau H := by
    intro q hq
    have hsub : Sq q ⊆ A (rowLines q).1 ∪ A (rowLines q).2.1 ∪ A (rowLines q).2.2 := by
      intro z hz
      rw [Finset.mem_biUnion] at hz
      obtain ⟨l, hl', hzl⟩ := hz
      rw [Finset.mem_filter] at hl'
      rcases rowLines_spec q l hl'.2 with rfl | rfl | rfl <;> simp [hzl]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (A (rowLines q).1 ∪ A (rowLines q).2.1) (A (rowLines q).2.2)
    have h3 := Finset.card_union_le (A (rowLines q).1) (A (rowLines q).2.1)
    have := hload q hq
    omega
  choose F hFmem hFdisj using fun q : {q : Fin 7 // 2 ≤ q.val} =>
    exists_reply (H := H) (hSq q.1 q.2)
  let Fr : Fin 7 → Finset V := fun q =>
    if h2 : 2 ≤ q.val then F ⟨q, h2⟩ else if q = 0 then E else E'
  refine fano_cert H p A hcov Fr ?_ ?_
  · intro q
    by_cases h2 : 2 ≤ q.val
    · simp only [Fr, h2, dite_true]; exact hFmem _
    · simp only [Fr, h2, dite_false]
      split_ifs
      · exact hE
      · exact hE'
  · intro q x hx l hql hxA
    by_cases h2 : 2 ≤ q.val
    · simp only [Fr, h2, dite_true] at hx
      have hpx : p x ∈ F ⟨q, h2⟩ := hp _ (hFmem _) x hx
      have hin : p x ∈ Sq q := by
        rw [Finset.mem_biUnion]
        exact ⟨l, by simpa using hql, hxA⟩
      exact (Finset.disjoint_left.mp (hFdisj ⟨q, h2⟩)) hpx hin
    · simp only [Fr, h2, dite_false] at hx
      by_cases hq0 : q = 0
      · simp only [hq0, ite_true] at hx
        subst hq0
        exact Finset.disjoint_left.mp (h0 l (fano_zero' l hql)) hxA (Finset.mem_image_of_mem p hx)
      · simp only [hq0, ite_false] at hx
        have hq1 : q = 1 := by
          have : q.val < 2 := by omega
          have : q.val ≠ 0 := fun h => hq0 (Fin.ext h)
          exact Fin.ext (by omega)
        subst hq1
        exact Finset.disjoint_left.mp (h1 l (fano_one l hql)) hxA (Finset.mem_image_of_mem p hx)

/-- Parte de un conjunto en dos piezas contenidas en él. -/
theorem split2_sub (s : Finset V) (c1 c2 : ℕ) (h : s.card ≤ c1 + c2) :
    ∃ s1 s2 : Finset V, s1 ⊆ s ∧ s2 ⊆ s ∧ s ⊆ s1 ∪ s2 ∧ s1.card ≤ c1 ∧ s2.card ≤ c2 := by
  by_cases hc : s.card ≤ c1
  · exact ⟨s, ∅, subset_rfl, by simp, by simp, hc, by simp⟩
  · obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (show c1 ≤ s.card by omega)
    refine ⟨t, s \ t, ht, Finset.sdiff_subset, ?_, htc.le, ?_⟩
    · intro x hx
      by_cases hxt : x ∈ t <;> simp [hxt, hx]
    · rw [Finset.card_sdiff_of_subset ht]; omega

/-- **Lema 22.1, forma de capacidades.** -/
theorem lemma_221_cap [Fintype V] (H : Finset (Finset V)) (p : V → V) (hp : IsProjection H p)
    (E E' : Finset V) (hE : E ∈ H) (hE' : E' ∈ H) (y ρ a2 b2 g : ℕ)
    (hc00 : (Finset.univ.image p \ (E.image p ∪ E'.image p)).card ≤ y + 4 * ρ)
    (hc01 : (E'.image p \ E.image p).card ≤ 2 * a2)
    (hc10 : (E.image p \ E'.image p).card ≤ 2 * b2)
    (hc11 : (E.image p ∩ E'.image p).card ≤ 2 * g)
    (hl2 : y + 2 * g < tau H) (hl3 : 2 * ρ + a2 + b2 + g < tau H) : ¬ P7 H := by
  set P := E.image p with hP
  set P' := E'.image p with hP'
  obtain ⟨Y0, Rr, hY0, hRr, hYR, hY0c, hRrc⟩ :=
    split2_sub (Finset.univ.image p \ (P ∪ P')) y (4 * ρ) hc00
  obtain ⟨R, hRc, hRs, hRv⟩ := split_cover_sub 4 ρ Rr hRrc
  obtain ⟨B, hBc, hBs, hBv⟩ := split_cover_sub 2 a2 _ (by simpa [mul_comm] using hc01)
  obtain ⟨C, hCc, hCs, hCv⟩ := split_cover_sub 2 b2 _ (by simpa [mul_comm] using hc10)
  obtain ⟨D, hDc, hDs, hDv⟩ := split_cover_sub 2 g _ (by simpa [mul_comm] using hc11)
  -- siete átomos: línea 0 = Y0, 1 = R0∪B0, 2 = R1∪B1, 3 = R2∪C0, 4 = R3∪C1, 5 = D0, 6 = D1
  let A : Fin 7 → Finset V := ![Y0, R 0 ∪ B 0, R 1 ∪ B 1, R 2 ∪ C 0, R 3 ∪ C 1, D 0, D 1]
  have hR' : ∀ i, R i ⊆ Finset.univ.image p \ (P ∪ P') := fun i => (hRs i).trans hRr
  have hdisjP : ∀ z, z ∈ Finset.univ.image p \ (P ∪ P') → z ∉ P ∧ z ∉ P' := by
    intro z hz
    have := (Finset.mem_sdiff.mp hz).2
    simp only [Finset.mem_union, not_or] at this
    exact this
  refine fano_two H p hp E E' hE hE' A ?_ ?_ ?_ ?_
  · -- cobertura
    intro v
    have hv : p v ∈ Finset.univ.image p := Finset.mem_image_of_mem p (Finset.mem_univ v)
    by_cases hvP : p v ∈ P
    · by_cases hvP' : p v ∈ P'
      · obtain ⟨j, hj⟩ := hDv (p v) (Finset.mem_inter.mpr ⟨hvP, hvP'⟩)
        fin_cases j
        · exact ⟨5, by simpa [A] using hj⟩
        · exact ⟨6, by simpa [A] using hj⟩
      · obtain ⟨j, hj⟩ := hCv (p v) (Finset.mem_sdiff.mpr ⟨hvP, hvP'⟩)
        fin_cases j
        · exact ⟨3, by simp [A]; right; simpa using hj⟩
        · exact ⟨4, by simp [A]; right; simpa using hj⟩
    · by_cases hvP' : p v ∈ P'
      · obtain ⟨j, hj⟩ := hBv (p v) (Finset.mem_sdiff.mpr ⟨hvP', hvP⟩)
        fin_cases j
        · exact ⟨1, by simp [A]; right; simpa using hj⟩
        · exact ⟨2, by simp [A]; right; simpa using hj⟩
      · have hmem : p v ∈ Finset.univ.image p \ (P ∪ P') :=
          Finset.mem_sdiff.mpr ⟨hv, by simp [hvP, hvP']⟩
        have := hYR hmem
        rcases Finset.mem_union.mp this with h | h
        · exact ⟨0, by simpa [A] using h⟩
        · obtain ⟨j, hj⟩ := hRv (p v) h
          fin_cases j
          · exact ⟨1, by simp [A]; left; simpa using hj⟩
          · exact ⟨2, by simp [A]; left; simpa using hj⟩
          · exact ⟨3, by simp [A]; left; simpa using hj⟩
          · exact ⟨4, by simp [A]; left; simpa using hj⟩
  · -- líneas 0,1,2 fuera de P
    intro l hl
    rw [Finset.disjoint_left]
    intro z hz hzP
    rcases hl with rfl | rfl | rfl
    · exact (hdisjP z (hY0 hz)).1 hzP
    · simp only [A, Matrix.cons_val_one, Matrix.cons_val_zero, Finset.mem_union] at hz
      rcases hz with h | h
      · exact (hdisjP z (hR' 0 h)).1 hzP
      · exact (Finset.mem_sdiff.mp (hBs 0 h)).2 hzP
    · have hz' : z ∈ R 1 ∪ B 1 := hz
      rcases Finset.mem_union.mp hz' with h | h
      · exact (hdisjP z (hR' 1 h)).1 hzP
      · exact (Finset.mem_sdiff.mp (hBs 1 h)).2 hzP
  · -- líneas 0,3,4 fuera de P'
    intro l hl
    rw [Finset.disjoint_left]
    intro z hz hzP
    rcases hl with rfl | rfl | rfl
    · exact (hdisjP z (hY0 hz)).2 hzP
    · have hz' : z ∈ R 2 ∪ C 0 := hz
      rcases Finset.mem_union.mp hz' with h | h
      · exact (hdisjP z (hR' 2 h)).2 hzP
      · exact (Finset.mem_sdiff.mp (hCs 0 h)).2 hzP
    · have hz' : z ∈ R 3 ∪ C 1 := hz
      rcases Finset.mem_union.mp hz' with h | h
      · exact (hdisjP z (hR' 3 h)).2 hzP
      · exact (Finset.mem_sdiff.mp (hCs 1 h)).2 hzP
  · -- cargas de las filas libres
    intro q hq
    have u : ∀ s t : Finset V, (s ∪ t).card ≤ s.card + t.card := fun s t => Finset.card_union_le s t
    have c1 : (A 1).card ≤ ρ + a2 := le_trans (u _ _) (add_le_add (hRc 0) (hBc 0))
    have c2 : (A 2).card ≤ ρ + a2 := le_trans (u _ _) (add_le_add (hRc 1) (hBc 1))
    have c3 : (A 3).card ≤ ρ + b2 := le_trans (u _ _) (add_le_add (hRc 2) (hCc 0))
    have c4 : (A 4).card ≤ ρ + b2 := le_trans (u _ _) (add_le_add (hRc 3) (hCc 1))
    have c0 : (A 0).card ≤ y := hY0c
    have c5 : (A 5).card ≤ g := hDc 0
    have c6 : (A 6).card ≤ g := hDc 1
    fin_cases q <;> simp [rowLines] at hq ⊢ <;> omega

/-- **Lema 22.1 (ventana de dos filas), forma entera.** Con `N = |p(V)|`, `s = |p(E)|`,
`s' = |p(E')|` y `J = |p(E) ∩ p(E')|`: si `s + s' + 8 ≤ 2τ + J` y `J + 10 + N ≤ 3τ`,
con además `2τ ≤ N + 8` (rango del teorema: `N ≥ 7τ/3`), entonces `H` no cumple `P₇`.
(Sin esta última hipótesis falta `J ≤ τ − 1`, que la ventana no implica si `N < 2τ − 4`.) (g-cons: `s+s'-2τ+4 ≤ J ≤ 3τ-N-5`, comprobada fuera de Lean.) -/
theorem lemma_221_window [Fintype V] (H : Finset (Finset V)) (p : V → V) (hp : IsProjection H p)
    (E E' : Finset V) (hE : E ∈ H) (hE' : E' ∈ H)
    (hlow : (E.image p).card + (E'.image p).card + 8 ≤ 2 * tau H + (E.image p ∩ E'.image p).card)
    (hhigh : (E.image p ∩ E'.image p).card + 10 + (Finset.univ.image p).card ≤ 3 * tau H)
    (h2t : 2 * tau H ≤ (Finset.univ.image p).card + 8) :
    ¬ P7 H := by
  set R := Finset.univ.image p with hR
  set P := E.image p with hP
  set P' := E'.image p with hP'
  have hPR : P ⊆ R := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image_of_mem p (Finset.mem_univ x)
  have hPR' : P' ⊆ R := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image_of_mem p (Finset.mem_univ x)
  have e00 : (R \ (P ∪ P')).card + (P ∪ P').card = R.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.union_subset hPR hPR')
  have eU : (P ∪ P').card + (P ∩ P').card = P.card + P'.card := Finset.card_union_add_card_inter P P'
  have e01 : (P' \ P).card + (P' ∩ P).card = P'.card := Finset.card_sdiff_add_card_inter P' P
  have e10 : (P \ P').card + (P ∩ P').card = P.card := Finset.card_sdiff_add_card_inter P P'
  rw [Finset.inter_comm P' P] at e01
  set I := (R \ (P ∪ P')).card
  set a := (P' \ P).card
  set b := (P \ P').card
  set J := (P ∩ P').card
  set t := tau H
  refine lemma_221_cap H p hp E E' hE hE' (R.card + 8 - 2 * t) ((I - (R.card + 8 - 2 * t) + 3) / 4)
    ((a + 1) / 2) ((b + 1) / 2) ((J + 1) / 2) ?g1 ?g2 ?g3 ?g4 ?g5 ?g6
  case g1 => simp only [← hR, ← hP, ← hP']; omega
  case g2 => simp only [← hR, ← hP, ← hP']; omega
  case g3 => simp only [← hR, ← hP, ← hP']; omega
  case g4 => simp only [← hR, ← hP, ← hP']; omega
  case g5 => omega
  case g6 => omega

end Erdos644
