import Erdos644.Defs
import Erdos644.Cobertura

set_option linter.unusedSectionVars false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

/-- **Núcleo combinatorio.** Si las `F i` son disjuntas de `E` y no tienen punto común, entonces
`E` y las `F i` no admiten una transversal de a lo sumo dos puntos. -/
theorem no_two_transversal {ι : Type*} [Nonempty ι] (E : Finset V) (F : ι → Finset V)
    (hd : ∀ i, Disjoint (F i) E) (hno : ∀ x, ∃ i, x ∉ F i)
    (X : Finset V) (hX : X.card ≤ 2) (hE : ∃ x ∈ X, x ∈ E)
    (hF : ∀ i, ∃ x ∈ X, x ∈ F i) : False := by
  obtain ⟨x0, hx0X, hx0E⟩ := hE
  -- los puntos de `X` fuera de `E`
  set X' := X.filter (fun x => x ∉ E) with hX'
  have hsub : X' ⊆ X.erase x0 := by
    intro x hx
    rw [hX', Finset.mem_filter] at hx
    exact Finset.mem_erase.mpr ⟨fun h => hx.2 (h ▸ hx0E), hx.1⟩
  have hcard : X'.card ≤ 1 := by
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx0X] at this
    omega
  -- cada `F i` se corta con `X` fuera de `E`
  have hmem : ∀ i, ∃ x ∈ X', x ∈ F i := by
    intro i
    obtain ⟨x, hxX, hxF⟩ := hF i
    refine ⟨x, ?_, hxF⟩
    rw [hX', Finset.mem_filter]
    exact ⟨hxX, fun hxE => (Finset.disjoint_left.mp (hd i)) hxF hxE⟩
  obtain ⟨i0⟩ := ‹Nonempty ι›
  obtain ⟨y, hyX', hyF0⟩ := hmem i0
  -- `y` es el único punto de `X'` y está en todas las `F i`
  have hall : ∀ i, y ∈ F i := by
    intro i
    obtain ⟨z, hzX', hzF⟩ := hmem i
    have := Finset.card_le_one.mp hcard z hzX' y hyX'
    exact this ▸ hzF
  obtain ⟨i, hi⟩ := hno y
  exact hi (hall i)

/-- **Lema P (1 + 6).** Si `E ∈ H`, las aristas de `H` tienen a lo sumo `k` puntos y
`k + 5 ≤ 5 · τ(H^E)`, entonces `H` no cumple `P₇`. -/
theorem lemma_P (H : Finset (Finset V)) (k : ℕ) (hrank : RankLE H k)
    (E : Finset V) (hE : E ∈ H)
    (htau : k + 5 ≤ 5 * tau (H.filter (fun F => Disjoint F E))) : ¬ P7 H := by
  intro hP7
  set H' := H.filter (fun F => Disjoint F E) with hH'
  have hpos : 0 < tau H' := by omega
  -- primera arista `F1` de `H^E`
  obtain ⟨F1, hF1, -⟩ := exists_reply (H := H') (S := ∅) (by simpa using hpos)
  have hF1' : F1 ∈ H ∧ Disjoint F1 E := by
    rw [hH', Finset.mem_filter] at hF1; exact hF1
  have hF1card : F1.card ≤ k := hrank F1 hF1'.1
  -- se parte `F1` en cinco piezas de tamaño ≤ ⌈k/5⌉
  obtain ⟨A, hAcard, hAcov⟩ := split_cover 5 ((k + 4) / 5) F1 (by omega)
  have hAlt : ∀ i, (A i).card < tau H' := fun i => by have := hAcard i; omega
  -- evitación sucesiva: una arista de `H^E` disjunta de cada pieza
  choose G hGmem hGdisj using fun i => exists_reply (H := H') (hAlt i)
  let Fam : Fin 6 → Finset V := Fin.cons F1 G
  have hFam_mem : ∀ j, Fam j ∈ H ∧ Disjoint (Fam j) E := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [Fam] using hF1'
    · have := hGmem i
      rw [hH', Finset.mem_filter] at this
      simpa [Fam] using this
  have hno : ∀ x, ∃ j, x ∉ Fam j := by
    intro x
    by_cases hx : x ∈ F1
    · obtain ⟨i, hi⟩ := hAcov x hx
      refine ⟨i.succ, ?_⟩
      have := Finset.disjoint_left.mp (hGdisj i) 
      simp only [Fam, Fin.cons_succ]
      intro hxG
      exact (Finset.disjoint_left.mp (hGdisj i)) hxG hi
    · exact ⟨0, by simpa [Fam] using hx⟩
  -- las siete aristas
  set S : Finset (Finset V) := insert E (Finset.univ.image Fam) with hS
  have hSsub : S ⊆ H := by
    intro F hF
    rw [hS, Finset.mem_insert, Finset.mem_image] at hF
    rcases hF with rfl | ⟨j, -, rfl⟩
    · exact hE
    · exact (hFam_mem j).1
  have hScard : S.card ≤ 7 := by
    have h1 := Finset.card_insert_le E (Finset.univ.image Fam)
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 6))) (f := Fam)
    simp at h2
    rw [hS]
    omega
  obtain ⟨X, hX, htr⟩ := hP7 S hSsub hScard
  have hEhit : ∃ x ∈ X, x ∈ E := htr E (by simp [hS])
  have hFhit : ∀ j, ∃ x ∈ X, x ∈ Fam j := fun j => htr (Fam j) (by simp [hS])
  exact no_two_transversal E Fam (fun j => (hFam_mem j).2) hno X hX hEhit hFhit

end Erdos644
