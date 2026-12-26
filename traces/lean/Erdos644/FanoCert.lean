import Erdos644.Defs
import Erdos644.Cobertura
import Erdos644.FanoEstatico

set_option linter.unusedSectionVars false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

/-- Variante de `split_cover` con las piezas contenidas en `s`. -/
theorem split_cover_sub (m c : ℕ) : ∀ (s : Finset V), s.card ≤ m * c →
    ∃ A : Fin m → Finset V, (∀ i, (A i).card ≤ c) ∧ (∀ i, A i ⊆ s) ∧ ∀ x ∈ s, ∃ i, x ∈ A i := by
  induction m with
  | zero =>
    intro s h
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun x hx => ?_⟩
    have : s.card = 0 := by simpa using h
    rw [Finset.card_eq_zero] at this
    simp [this] at hx
  | succ m ih =>
    intro s h
    by_cases hc : s.card ≤ c
    · exact ⟨fun _ => s, fun _ => hc, fun _ => subset_rfl, fun x hx => ⟨0, hx⟩⟩
    · obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (show c ≤ s.card by omega)
      have hs' : (s \ t).card ≤ m * c := by
        rw [Finset.card_sdiff_of_subset ht, htc]
        have : (m + 1) * c = m * c + c := by ring
        omega
      obtain ⟨A', hA', hsub', hcov⟩ := ih (s \ t) hs'
      refine ⟨Fin.cons t A', ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using htc.le
        · simpa using hA' j
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ht
        · simpa using (hsub' j).trans Finset.sdiff_subset
      · intro x hx
        by_cases hxt : x ∈ t
        · exact ⟨0, by simpa using hxt⟩
        · obtain ⟨j, hj⟩ := hcov x (Finset.mem_sdiff.mpr ⟨hx, hxt⟩)
          exact ⟨j.succ, by simpa using hj⟩

/-- Cada fila `q ≠ 0` está en una recta por 0 (índice < 3) y en otras dos (índice ≥ 3). -/
theorem fano_rows : ∀ q : Fin 7, q ≠ 0 → ∃ a b c : Fin 7, a.val < 3 ∧ 3 ≤ b.val ∧ 3 ≤ c.val ∧
    ∀ l, q ∈ fanoLine l → l = a ∨ l = b ∨ l = c := by
  decide

/-- Las rectas por 0 son las de índice < 3. -/
theorem fano_zero : ∀ l : Fin 7, 0 ∈ fanoLine l → l.val < 3 := by
  decide

/-- **Certificado de Fano.** -/
theorem fano_cert (H : Finset (Finset V)) (p : V → V)
    (A : Fin 7 → Finset V) (hcov : ∀ v : V, ∃ l, p v ∈ A l)
    (F : Fin 7 → Finset V) (hF : ∀ q, F q ∈ H)
    (hav : ∀ q, ∀ x ∈ F q, ∀ l, q ∈ fanoLine l → p x ∉ A l) : ¬ P7 H := by
  intro hP7
  choose ℓ hℓ using hcov
  set S : Finset (Finset V) := Finset.univ.image F with hS
  have hSsub : S ⊆ H := by
    intro G hG
    rw [hS, Finset.mem_image] at hG
    obtain ⟨q, -, rfl⟩ := hG
    exact hF q
  have hScard : S.card ≤ 7 := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin 7))) (f := F)
    simpa [hS] using this
  obtain ⟨X, hX, htr⟩ := hP7 S hSsub hScard
  have hq : ∃ q : Fin 7, ∀ z ∈ X, q ∈ fanoLine (ℓ z) := by
    rcases exists_pair_cover hX with h | ⟨a, h⟩ | ⟨a, b, h⟩
    · subst h
      exact ⟨0, by simp⟩
    · subst h
      obtain ⟨q, hq, -⟩ := fano_inter (ℓ a) (ℓ a)
      exact ⟨q, by simpa using hq⟩
    · subst h
      obtain ⟨q, hqa, hqb⟩ := fano_inter (ℓ a) (ℓ b)
      refine ⟨q, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hqa
      · rw [Finset.mem_singleton.mp hz]; exact hqb
  obtain ⟨q, hq⟩ := hq
  obtain ⟨z, hzX, hzF⟩ := htr (F q) (by simp [hS])
  exact hav q z hzF (ℓ z) (hq z hzX) (hℓ z)

/-- **Proposición 21.1 (forma entera).** `E ∈ H`, proyección `p`; la parte exterior `p(V) ∖ p(E)`
tiene a lo sumo `3 c1` puntos y `p(E)` a lo sumo `4 c2`; si `c1 + 2 c2 < τ(H)`, `P₇` falla. -/
theorem fano_given [Fintype V] (H : Finset (Finset V)) (p : V → V) (hp : IsProjection H p)
    (E : Finset V) (hE : E ∈ H) (c1 c2 : ℕ)
    (hO : (Finset.univ.image p \ E.image p).card ≤ 3 * c1)
    (hP : (E.image p).card ≤ 4 * c2) (hτ : c1 + 2 * c2 < tau H) : ¬ P7 H := by
  obtain ⟨A1, hA1c, hA1s, hA1v⟩ := split_cover_sub 3 c1 _ hO
  obtain ⟨A2, hA2c, hA2s, hA2v⟩ := split_cover_sub 4 c2 _ hP
  -- átomos: las tres primeras rectas (por 0) fuera de `p(E)`, las cuatro restantes dentro
  let A : Fin 7 → Finset V := fun l =>
    if h : l.val < 3 then A1 ⟨l.val, h⟩ else A2 ⟨l.val - 3, by omega⟩
  have hAc : ∀ l, (A l).card ≤ (if l.val < 3 then c1 else c2) := by
    intro l
    by_cases h : l.val < 3
    · simp only [A, h, dite_true, ite_true]; exact hA1c _
    · simp only [A, h, dite_false, ite_false]; exact hA2c _
  have hAout : ∀ l, l.val < 3 → ∀ z ∈ A l, z ∈ Finset.univ.image p ∧ z ∉ E.image p := by
    intro l hl z hz
    simp only [A, hl, dite_true] at hz
    exact Finset.mem_sdiff.mp (hA1s _ hz)
  have hAin : ∀ l, ¬ l.val < 3 → ∀ z ∈ A l, z ∈ E.image p := by
    intro l hl z hz
    simp only [A, hl, dite_false] at hz
    exact hA2s _ hz
  have hcov : ∀ v : V, ∃ l, p v ∈ A l := by
    intro v
    by_cases hv : p v ∈ E.image p
    · obtain ⟨j, hj⟩ := hA2v (p v) hv
      refine ⟨⟨j.val + 3, by omega⟩, ?_⟩
      have : ¬ (j.val + 3 < 3) := by omega
      simp only [A, this, dite_false]
      simpa using hj
    · obtain ⟨j, hj⟩ := hA1v (p v) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem p (Finset.mem_univ v), hv⟩)
      refine ⟨⟨j.val, by omega⟩, ?_⟩
      simp only [A, show j.val < 3 from j.isLt, dite_true]
      exact hj
  -- consultas de las filas libres
  let Sq : Fin 7 → Finset V := fun q => (Finset.univ.filter (fun l => q ∈ fanoLine l)).biUnion A
  have hSq : ∀ q : Fin 7, q ≠ 0 → (Sq q).card < tau H := by
    intro q hq
    obtain ⟨a, b, c, ha, hb, hc, hl⟩ := fano_rows q hq
    have hsub : Sq q ⊆ A a ∪ A b ∪ A c := by
      intro z hz
      rw [Finset.mem_biUnion] at hz
      obtain ⟨l, hl', hzl⟩ := hz
      rw [Finset.mem_filter] at hl'
      rcases hl l hl'.2 with rfl | rfl | rfl <;> simp [hzl]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (A a ∪ A b) (A c)
    have h3 := Finset.card_union_le (A a) (A b)
    have ha' := hAc a; have hb' := hAc b; have hc' := hAc c
    simp only [show a.val < 3 from ha, ite_true, show ¬ b.val < 3 by omega,
      show ¬ c.val < 3 by omega, ite_false] at ha' hb' hc'
    omega
  choose F hFmem hFdisj using fun q : {q : Fin 7 // q ≠ 0} => exists_reply (H := H) (hSq q.1 q.2)
  let Fr : Fin 7 → Finset V := fun q => if h : q = 0 then E else F ⟨q, h⟩
  refine fano_cert H p A hcov Fr ?_ ?_
  · intro q
    by_cases h : q = 0
    · simp only [Fr, h, dite_true]; exact hE
    · simp only [Fr, h, dite_false]; exact hFmem _
  · intro q x hx l hql hxA
    by_cases h : q = 0
    · -- fila dada: `q = 0` está en las rectas de índice < 3
      simp only [Fr, h, dite_true] at hx
      have hl3 : l.val < 3 := fano_zero l (h ▸ hql)
      exact (hAout l hl3 _ hxA).2 (Finset.mem_image_of_mem p hx)
    · simp only [Fr, h, dite_false] at hx
      have hpx : p x ∈ F ⟨q, h⟩ := hp _ (hFmem _) x hx
      have hin : p x ∈ Sq q := by
        rw [Finset.mem_biUnion]
        exact ⟨l, by simpa using hql, hxA⟩
      exact (Finset.disjoint_left.mp (hFdisj ⟨q, h⟩)) hpx hin

end Erdos644
