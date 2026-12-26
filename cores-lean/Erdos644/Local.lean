/-
Erdős 644 · Proposición `local` de cores.tex (§2), con `Z` general.

Notación: consultas indexadas por las aristas de `K₄` sobre `0,1,2,3`;
emparejamientos perfectos `M₁ = {01,23}`, `M₂ = {02,13}`, `M₃ = {03,12}`, y
`X_ij = A_i ∪ A_j ∪ T_{M(ij)}`. Admisible: `|X_ij| + q_ij ≤ B` con reservas
`q₀₁ = q₀₂ = q₁₃ = 0` y
`q₀₃ = q₁₂ = q₂₃ = d + s`, donde `s` es el coste de prohibir un subconjunto de `Z` de tamaño
`≤ k` (`ForbidCost H Z k s`; la cota `s` concreta del manuscrito se prueba en `Greedy.lean`).

Generalización inocua respecto al manuscrito: solo se pide que `A₀,…,A₃` cubran `A`, que
`T₁,T₂,T₃` cubran `T` y que todo punto de una arista esté en `A ∪ T ∪ R ∪ Z`.
-/
import Erdos644.Defs

set_option linter.unusedSectionVars false
set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

/-- Un conjunto de tamaño ≤ 2 que contiene `x` está contenido en `{x, y}` para algún `y`. -/
theorem exists_subset_pair {X : Finset V} (hX : X.card ≤ 2) {x : V} (hx : x ∈ X) :
    ∃ y, ∀ v ∈ X, v = x ∨ v = y := by
  by_cases h : (X.erase x).Nonempty
  · obtain ⟨y, hy⟩ := h
    have h1 : (X.erase x).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hx]; omega
    rw [Finset.card_le_one] at h1
    refine ⟨y, fun v hv => ?_⟩
    by_cases hvx : v = x
    · exact Or.inl hvx
    · exact Or.inr (h1 v (Finset.mem_erase.mpr ⟨hvx, hv⟩) y hy)
  · refine ⟨x, fun v hv => ?_⟩
    left
    by_contra hvx
    exact h ⟨v, Finset.mem_erase.mpr ⟨hvx, hv⟩⟩

/-- **Regla de prohibición** de las filas 03 y 12, aplicada a un conjunto exterior `Y` con cota
`b`: con `P, Q, S ⊆ Y` de tamaño `≤ b`, se prohíben `P ∩ Q` y `min(b − |P∩Q|, |S \ (P∩Q)|)`
puntos más de `S \ (P∩Q)`. Toda respuesta que evite lo prohibido cumple
`|S ∩ E| ≤ |(P ∩ Q) \ S|`. -/
theorem forbid_rule (P Q S : Finset V) (b : ℕ) (hP : P.card ≤ b) (hS : S.card ≤ b) :
    ∃ F : Finset V, F.card ≤ b ∧ P ∩ Q ⊆ F ∧ F ⊆ (P ∩ Q) ∪ S ∧
      ∀ E : Finset V, Disjoint E F → (S ∩ E).card ≤ ((P ∩ Q) \ S).card := by
  have hPQ : (P ∩ Q).card ≤ b := (Finset.card_le_card Finset.inter_subset_left).trans hP
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq (s := S \ (P ∩ Q))
    (n := min (b - (P ∩ Q).card) (S \ (P ∩ Q)).card) (min_le_right _ _)
  refine ⟨(P ∩ Q) ∪ S', ?_, Finset.subset_union_left,
    Finset.union_subset_union subset_rfl (hS'sub.trans Finset.sdiff_subset), ?_⟩
  · have := Finset.card_union_le (P ∩ Q) S'
    omega
  · intro E hE
    have hsub : S ∩ E ⊆ (S \ (P ∩ Q)) \ S' := by
      intro v hv
      obtain ⟨hvS, hvE⟩ := Finset.mem_inter.mp hv
      have hn := Finset.disjoint_left.mp hE hvE
      simp only [Finset.mem_union, not_or] at hn
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvS, hn.1⟩, hn.2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hS'sub] at h1
    have h2 := Finset.card_sdiff_add_card_inter S (P ∩ Q)
    have h3 := Finset.card_sdiff_add_card_inter (P ∩ Q) S
    rw [Finset.inter_comm (P ∩ Q) S] at h3
    omega

/-- Fila 23: los dos conjuntos de la derecha son subconjuntos disjuntos de `P`, luego la unión
prohibida tiene tamaño `≤ |P|`. -/
theorem row23_bound (P Q S E03 E12 : Finset V)
    (h03 : (S ∩ E03).card ≤ ((P ∩ Q) \ S).card) (h12 : (Q ∩ E12).card ≤ ((P ∩ S) \ Q).card) :
    ((Q ∩ E12) ∪ (S ∩ E03)).card ≤ P.card := by
  have hdisj : Disjoint ((P ∩ S) \ Q) ((P ∩ Q) \ S) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hv hv'
    exact hv.2 hv'.1.2
  have hsub : ((P ∩ S) \ Q) ∪ ((P ∩ Q) \ S) ⊆ P := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hv
    rcases hv with h | h
    · exact h.1.1
    · exact h.1.1
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at h1
  have h2 := Finset.card_union_le (Q ∩ E12) (S ∩ E03)
  omega

/-- Una consulta `X` con `|X| + s ≤ B < τ` admite una respuesta que además evita un `W ⊆ Z`
de tamaño `≤ k`: se añade a la consulta la transversal `Y` de las aristas que cortan a `W`. -/
theorem exists_reply_forbid {H : Finset (Finset V)} {B : ℕ} (hB : B < tau H) {Z : Finset V}
    {k s : ℕ} (hforbid : ForbidCost H Z k s) (X W : Finset V) (hWZ : W ⊆ Z) (hWk : W.card ≤ k)
    (hX : X.card + s ≤ B) : ∃ E ∈ H, Disjoint E X ∧ Disjoint E W := by
  obtain ⟨Y, hY, hYW⟩ := hforbid W hWZ hWk
  obtain ⟨E, hE, hd⟩ := exists_reply (H := H) (S := X ∪ Y)
    (by have := Finset.card_union_le X Y; omega)
  refine ⟨E, hE, Finset.disjoint_of_subset_right Finset.subset_union_left hd, ?_⟩
  rw [Finset.disjoint_left]
  intro x hxE hxW
  obtain ⟨y, hyY, hyE⟩ := hYW E hE ⟨x, hxW, hxE⟩
  exact Finset.disjoint_left.mp hd hyE (Finset.mem_union_right _ hyY)

/-- **Proposición `local`** (con `Z` general). Para particiones admisibles (reservas
`0, 0, 0, d+s, d+s, d+s`), alguno de `X₀₁, X₀₂, X₁₃` tiene la propiedad de que toda arista
disjunta de él tiene más de `d` puntos en `R`. -/
theorem local_prop (H : Finset (Finset V)) (hP7 : P7 H) (B : ℕ) (hB : B < tau H)
    (A : Finset V) (hA : A ∈ H) (T R Z : Finset V)
    (hcov : ∀ E ∈ H, ∀ v ∈ E, v ∈ A ∨ v ∈ T ∨ v ∈ R ∨ v ∈ Z)
    (k : ℕ) (hZk : ∀ E ∈ H, (E ∩ Z).card ≤ k) (s : ℕ) (hforbid : ForbidCost H Z k s) (d : ℕ)
    (A0 A1 A2 A3 T1 T2 T3 : Finset V)
    (hAcov : A ⊆ A0 ∪ A1 ∪ A2 ∪ A3) (hTcov : T ⊆ T1 ∪ T2 ∪ T3)
    (h01 : (A0 ∪ A1 ∪ T1).card ≤ B) (h02 : (A0 ∪ A2 ∪ T2).card ≤ B)
    (h13 : (A1 ∪ A3 ∪ T2).card ≤ B)
    (h03 : (A0 ∪ A3 ∪ T3).card + (d + s) ≤ B) (h12 : (A1 ∪ A2 ∪ T3).card + (d + s) ≤ B)
    (h23 : (A2 ∪ A3 ∪ T1).card + (d + s) ≤ B) :
    (∀ E ∈ H, Disjoint E (A0 ∪ A1 ∪ T1) → d < (E ∩ R).card) ∨
    (∀ E ∈ H, Disjoint E (A0 ∪ A2 ∪ T2) → d < (E ∩ R).card) ∨
    (∀ E ∈ H, Disjoint E (A1 ∪ A3 ∪ T2) → d < (E ∩ R).card) := by
  by_contra hcon
  simp only [not_or, not_forall, not_lt, exists_prop] at hcon
  obtain ⟨⟨E01, hE01, hd01, hr01⟩, ⟨E02, hE02, hd02, hr02⟩, ⟨E13, hE13, hd13, hr13⟩⟩ := hcon
  have hz : ∀ E ∈ H, (E ∩ Z).card ≤ k := hZk
  have hZsub : ∀ E E' E'' : Finset V, (E ∩ Z) ∩ (E' ∩ Z) ∪ (E'' ∩ Z) ⊆ Z := by
    intro E E' E'' x hx
    simp only [Finset.mem_union, Finset.mem_inter] at hx
    rcases hx with h | h
    · exact h.1.2
    · exact h.2
  -- Fila 03: prohibir P ∩ Q y más puntos de S, en R y en Z
  obtain ⟨F03R, hF03R, hPQR, -, hb03R⟩ :=
    forbid_rule (E01 ∩ R) (E02 ∩ R) (E13 ∩ R) d hr01 hr13
  obtain ⟨F03Z, hF03Z, hPQZ, hF03Zs, hb03Z⟩ :=
    forbid_rule (E01 ∩ Z) (E02 ∩ Z) (E13 ∩ Z) k (hz _ hE01) (hz _ hE13)
  obtain ⟨E03, hE03, hd03, hw03⟩ := exists_reply_forbid hB hforbid ((A0 ∪ A3 ∪ T3) ∪ F03R) F03Z
    (hF03Zs.trans (hZsub _ _ _)) hF03Z
    (by have := Finset.card_union_le (A0 ∪ A3 ∪ T3) F03R; omega)
  -- Fila 12: prohibir P ∩ S y más puntos de Q
  obtain ⟨F12R, hF12R, hPSR, -, hb12R⟩ :=
    forbid_rule (E01 ∩ R) (E13 ∩ R) (E02 ∩ R) d hr01 hr02
  obtain ⟨F12Z, hF12Z, hPSZ, hF12Zs, hb12Z⟩ :=
    forbid_rule (E01 ∩ Z) (E13 ∩ Z) (E02 ∩ Z) k (hz _ hE01) (hz _ hE02)
  obtain ⟨E12, hE12, hd12, hw12⟩ := exists_reply_forbid hB hforbid ((A1 ∪ A2 ∪ T3) ∪ F12R) F12Z
    (hF12Zs.trans (hZsub _ _ _)) hF12Z
    (by have := Finset.card_union_le (A1 ∪ A2 ∪ T3) F12R; omega)
  -- Fila 23: prohibir (Q ∩ E12) ∪ (S ∩ E03), en R y en Z
  have hF23R := row23_bound (E01 ∩ R) (E02 ∩ R) (E13 ∩ R) E03 E12
    (hb03R E03 (Finset.disjoint_of_subset_right Finset.subset_union_right hd03))
    (hb12R E12 (Finset.disjoint_of_subset_right Finset.subset_union_right hd12))
  have hF23Z := row23_bound (E01 ∩ Z) (E02 ∩ Z) (E13 ∩ Z) E03 E12 (hb03Z E03 hw03)
    (hb12Z E12 hw12)
  obtain ⟨E23, hE23, hd23, hw23⟩ := exists_reply_forbid hB hforbid
    ((A2 ∪ A3 ∪ T1) ∪ (((E02 ∩ R) ∩ E12) ∪ ((E13 ∩ R) ∩ E03)))
    (((E02 ∩ Z) ∩ E12) ∪ ((E13 ∩ Z) ∩ E03))
    (by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_inter] at hx
      rcases hx with h | h
      · exact h.1.2
      · exact h.1.2)
    (hF23Z.trans (hz _ hE01))
    (by
      have := Finset.card_union_le (A2 ∪ A3 ∪ T1) (((E02 ∩ R) ∩ E12) ∪ ((E13 ∩ R) ∩ E03))
      omega)
  -- Ningún punto exterior está en las tres respuestas de una estrella
  have ex0 : ∀ v, v ∈ E01 → v ∈ E02 → v ∈ E03 → v ∈ R ∨ v ∈ Z → False := by
    intro v h1 h2 h3 hv
    rcases hv with hv | hv
    · exact Finset.disjoint_left.mp hd03 h3 (Finset.mem_union_right _ (hPQR (by simp [h1, h2, hv])))
    · exact Finset.disjoint_left.mp hw03 h3 (hPQZ (by simp [h1, h2, hv]))
  have ex1 : ∀ v, v ∈ E01 → v ∈ E12 → v ∈ E13 → v ∈ R ∨ v ∈ Z → False := by
    intro v h1 h2 h3 hv
    rcases hv with hv | hv
    · exact Finset.disjoint_left.mp hd12 h2 (Finset.mem_union_right _ (hPSR (by simp [h1, h3, hv])))
    · exact Finset.disjoint_left.mp hw12 h2 (hPSZ (by simp [h1, h3, hv]))
  have ex2 : ∀ v, v ∈ E02 → v ∈ E12 → v ∈ E23 → v ∈ R ∨ v ∈ Z → False := by
    intro v h1 h2 h3 hv
    rcases hv with hv | hv
    · exact Finset.disjoint_left.mp hd23 h3 (by simp [h1, h2, hv])
    · exact Finset.disjoint_left.mp hw23 h3 (by simp [h1, h2, hv])
  have ex3 : ∀ v, v ∈ E03 → v ∈ E13 → v ∈ E23 → v ∈ R ∨ v ∈ Z → False := by
    intro v h1 h2 h3 hv
    rcases hv with hv | hv
    · exact Finset.disjoint_left.mp hd23 h3 (by simp [h1, h2, hv])
    · exact Finset.disjoint_left.mp hw23 h3 (by simp [h1, h2, hv])
  -- Las siete aristas tienen una transversal de tamaño ≤ 2
  obtain ⟨X, hXcard, hXtr⟩ := hP7 [A, E01, E02, E13, E03, E12, E23].toFinset
    (by
      intro E hE
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    ((List.toFinset_card_le _).trans (by simp))
  have hmem : ∀ E, E ∈ [A, E01, E02, E13, E03, E12, E23] → ∃ x ∈ X, x ∈ E :=
    fun E hE => hXtr E (List.mem_toFinset.mpr hE)
  obtain ⟨x, hxX, hxA⟩ := hmem A (by simp)
  obtain ⟨y, hy⟩ := exists_subset_pair hXcard hxX
  have two : ∀ E, E ∈ [A, E01, E02, E13, E03, E12, E23] → x ∈ E ∨ y ∈ E := by
    intro E hE
    obtain ⟨v, hvX, hvE⟩ := hmem E hE
    rcases hy v hvX with rfl | rfl
    · exact Or.inl hvE
    · exact Or.inr hvE
  have c01 := two E01 (by simp)
  have c02 := two E02 (by simp)
  have c13 := two E13 (by simp)
  have c03 := two E03 (by simp)
  have c12 := two E12 (by simp)
  have c23 := two E23 (by simp)
  have hxc : x ∈ A0 ∨ x ∈ A1 ∨ x ∈ A2 ∨ x ∈ A3 := by
    have := hAcov hxA; simp only [Finset.mem_union] at this; simpa only [or_assoc] using this
  -- clase del otro punto y
  have hyc : ∀ E ∈ H, y ∈ E → y ∈ A0 ∨ y ∈ A1 ∨ y ∈ A2 ∨ y ∈ A3 ∨ y ∈ T1 ∨ y ∈ T2 ∨ y ∈ T3 ∨
      (y ∈ R ∨ y ∈ Z) := by
    intro E hE hyE
    rcases hcov E hE y hyE with h | h | h | h
    · have := hAcov h; simp only [Finset.mem_union] at this
      rcases this with ((h | h) | h) | h <;> simp only [h, true_or, or_true]
    · have := hTcov h; simp only [Finset.mem_union] at this
      rcases this with (h | h) | h <;> simp only [h, true_or, or_true]
    · simp only [h, true_or, or_true]
    · simp only [h, true_or, or_true]
  clear hmem two hy hXtr
  -- el punto x ∈ A_i no está en ninguna respuesta de la estrella i; luego y está en las tres
  rcases hxc with hx | hx | hx | hx
  · -- estrella
    have hy0 : y ∈ E01 := c01.resolve_left
      (fun h => Finset.disjoint_left.mp hd01 h (by simp [hx]))
    have hy1 : y ∈ E02 := c02.resolve_left
      (fun h => Finset.disjoint_left.mp hd02 h (by simp [hx]))
    have hy2 : y ∈ E03 := c03.resolve_left
      (fun h => Finset.disjoint_left.mp hd03 h (by simp [hx]))
    rcases hyc _ hE01 hy0 with hy | hy | hy | hy | hy | hy | hy | hy
    pick_goal 8
    · exact ex0 y hy0 hy1 hy2 hy
    all_goals first
        | (apply Finset.disjoint_left.mp hd01 hy0; simp [hy]; done) |
        (apply Finset.disjoint_left.mp hd02 hy1; simp [hy]; done) |
        (apply Finset.disjoint_left.mp hd03 hy2; simp [hy]; done)
  · -- estrella
    have hy0 : y ∈ E01 := c01.resolve_left
      (fun h => Finset.disjoint_left.mp hd01 h (by simp [hx]))
    have hy1 : y ∈ E12 := c12.resolve_left
      (fun h => Finset.disjoint_left.mp hd12 h (by simp [hx]))
    have hy2 : y ∈ E13 := c13.resolve_left
      (fun h => Finset.disjoint_left.mp hd13 h (by simp [hx]))
    rcases hyc _ hE01 hy0 with hy | hy | hy | hy | hy | hy | hy | hy
    pick_goal 8
    · exact ex1 y hy0 hy1 hy2 hy
    all_goals first
        | (apply Finset.disjoint_left.mp hd01 hy0; simp [hy]; done) |
        (apply Finset.disjoint_left.mp hd12 hy1; simp [hy]; done) |
        (apply Finset.disjoint_left.mp hd13 hy2; simp [hy]; done)
  · -- estrella
    have hy0 : y ∈ E02 := c02.resolve_left
      (fun h => Finset.disjoint_left.mp hd02 h (by simp [hx]))
    have hy1 : y ∈ E12 := c12.resolve_left
      (fun h => Finset.disjoint_left.mp hd12 h (by simp [hx]))
    have hy2 : y ∈ E23 := c23.resolve_left
      (fun h => Finset.disjoint_left.mp hd23 h (by simp [hx]))
    rcases hyc _ hE02 hy0 with hy | hy | hy | hy | hy | hy | hy | hy
    pick_goal 8
    · exact ex2 y hy0 hy1 hy2 hy
    all_goals first
        | (apply Finset.disjoint_left.mp hd02 hy0; simp [hy]; done) |
        (apply Finset.disjoint_left.mp hd12 hy1; simp [hy]; done) |
        (apply Finset.disjoint_left.mp hd23 hy2; simp [hy]; done)
  · -- estrella
    have hy0 : y ∈ E03 := c03.resolve_left
      (fun h => Finset.disjoint_left.mp hd03 h (by simp [hx]))
    have hy1 : y ∈ E13 := c13.resolve_left
      (fun h => Finset.disjoint_left.mp hd13 h (by simp [hx]))
    have hy2 : y ∈ E23 := c23.resolve_left
      (fun h => Finset.disjoint_left.mp hd23 h (by simp [hx]))
    rcases hyc _ hE03 hy0 with hy | hy | hy | hy | hy | hy | hy | hy
    pick_goal 8
    · exact ex3 y hy0 hy1 hy2 hy
    all_goals first
        | (apply Finset.disjoint_left.mp hd03 hy0; simp [hy]; done) |
        (apply Finset.disjoint_left.mp hd13 hy1; simp [hy]; done) |
        (apply Finset.disjoint_left.mp hd23 hy2; simp [hy]; done)

/-- Última afirmación de la Proposición `local`: cada uno de `X₀₁, X₀₂, X₁₃` tiene una
arista disjunta (porque su tamaño es `≤ B < τ`). -/
theorem local_prop_replies (H : Finset (Finset V)) (B : ℕ) (hB : B < tau H)
    (A0 A1 A2 A3 T1 T2 : Finset V)
    (h01 : (A0 ∪ A1 ∪ T1).card ≤ B) (h02 : (A0 ∪ A2 ∪ T2).card ≤ B)
    (h13 : (A1 ∪ A3 ∪ T2).card ≤ B) :
    (∃ E ∈ H, Disjoint E (A0 ∪ A1 ∪ T1)) ∧ (∃ E ∈ H, Disjoint E (A0 ∪ A2 ∪ T2)) ∧
      (∃ E ∈ H, Disjoint E (A1 ∪ A3 ∪ T2)) :=
  ⟨exists_reply (by omega), exists_reply (by omega), exists_reply (by omega)⟩

end Erdos644
