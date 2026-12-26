import Erdos644.Traza039

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos644

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bajo `P₇`, siete aristas cualesquiera (con índices) tienen una transversal de dos puntos. -/
theorem dos_puntos (H : Finset (Finset V)) (p7 : P7 H) (G : Fin 7 → Finset V) (GH : ∀ i, G i ∈ H) :
    ∃ x y : V, ∀ i, x ∈ G i ∨ y ∈ G i := by
  by_contra h
  refine no_P7_de_posiciones H G GH (fun v => Finset.univ.filter (fun i => v ∉ G i)) (fun x y => ?_)
    (fun i v hv hi => (Finset.mem_filter.mp hi).2 hv) p7
  by_contra hn
  refine h ⟨x, y, fun i => ?_⟩
  by_contra hh
  simp only [not_or] at hh
  exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.1⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2⟩⟩

/-- Número de las seis aristas que contienen `x`. -/
def grado (E : Fin 6 → Finset V) (x : V) : ℕ := (Finset.univ.filter (fun i => x ∈ E i)).card

def puntosT (E : Fin 6 → Finset V) : Finset V := Finset.univ.filter (fun x => grado E x = 3)

def puntosY2 (E : Fin 6 → Finset V) : Finset V := Finset.univ.filter (fun x => grado E x = 2)

/-- `T′`: puntos de `T` cuya clase complementaria está poblada. -/
def puntosT' (E : Fin 6 → Finset V) : Finset V :=
  Finset.univ.filter (fun x => grado E x = 3 ∧ ∃ y, ∀ i, (y ∈ E i ↔ x ∉ E i))

theorem puntosT'_sub (E : Fin 6 → Finset V) : puntosT' E ⊆ puntosT E := fun x hx =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩

/-- **Lema H′.** `T′` es transversal. -/
theorem hexagono_H (H : Finset (Finset V)) (p7 : P7 H) (E : Fin 6 → Finset V) (EH : ∀ i, E i ∈ H)
    (deg : ∀ x, grado E x ≤ 3) : tau H ≤ (puntosT' E).card := by
  refine tau_le_card (fun F hF => ?_)
  by_contra no
  push Not at no
  obtain ⟨x, y, c⟩ := dos_puntos H p7 (Fin.cons F E) (Fin.cases hF EH)
  have cF : x ∈ F ∨ y ∈ F := by simpa using c 0
  have cE : ∀ i, x ∈ E i ∨ y ∈ E i := fun i => by simpa using c i.succ
  obtain ⟨sx, hsx⟩ : ∃ s, s = Finset.univ.filter (fun i => x ∈ E i) := ⟨_, rfl⟩
  obtain ⟨sy, hsy⟩ : ∃ s, s = Finset.univ.filter (fun i => y ∈ E i) := ⟨_, rfl⟩
  have gx : sx.card = grado E x := by rw [hsx]; rfl
  have gy : sy.card = grado E y := by rw [hsy]; rfl
  have un : sx ∪ sy = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i => ?_
    rw [hsx, hsy, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases cE i with h | h
    · exact Or.inl ⟨Finset.mem_univ _, h⟩
    · exact Or.inr ⟨Finset.mem_univ _, h⟩
  have h1 := Finset.card_union_add_card_inter sx sy
  rw [un, Finset.card_univ, Fintype.card_fin] at h1
  have dx := deg x
  have dy := deg y
  have gx3 : grado E x = 3 := by omega
  have gy3 : grado E y = 3 := by omega
  have dis : sx ∩ sy = ∅ := Finset.card_eq_zero.mp (by omega)
  have comp : ∀ i, (y ∈ E i ↔ x ∉ E i) := fun i => by
    constructor
    · intro hy hx
      have : i ∈ sx ∩ sy := by
        rw [hsx, hsy, Finset.mem_inter, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hx⟩, Finset.mem_univ _, hy⟩
      rw [dis] at this
      simp at this
    · intro hx
      exact (cE i).resolve_left hx
  have xT : x ∈ puntosT' E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, gx3, y, comp⟩
  have yT : y ∈ puntosT' E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, gy3, x, fun i => by
    have := comp i
    tauto⟩
  rcases cF with h | h
  · exact no x xT h
  · exact no y yT h

/-- **Lema G2 de g-red** (turno 6). Vale para cualquiera de las seis aristas `E i`. -/
theorem hexagono_G2 (H : Finset (Finset V)) (p7 : P7 H) (E : Fin 6 → Finset V) (EH : ∀ i, E i ∈ H)
    (deg : ∀ x, grado E x ≤ 3) (i : Fin 6) :
    tau H ≤ (puntosT E).card + (puntosY2 E).card -
      ((puntosT E ∩ E i).card + (puntosY2 E).card) / 2 := by
  obtain ⟨T, hT⟩ : ∃ T, T = puntosT E := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = puntosY2 E := ⟨_, rfl⟩
  rw [← hT, ← hY]
  have mT : ∀ x, x ∈ T ↔ grado E x = 3 := fun x => by rw [hT]; simp [puntosT]
  have mY : ∀ x, x ∈ Y ↔ grado E x = 2 := fun x => by rw [hY]; simp [puntosY2]
  obtain ⟨W', hW'⟩ : ∃ W', W' = (T ∩ E i) ∪ Y := ⟨_, rfl⟩
  have W'c : W'.card = (T ∩ E i).card + Y.card := by
    rw [hW']
    refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hy => ?_)
    have h3 := (mT x).mp (Finset.mem_inter.mp hx).1
    have h2 := (mY x).mp hy
    omega
  obtain ⟨U, Us, Uc⟩ := Finset.exists_subset_card_eq (s := W') (n := W'.card / 2) (by omega)
  obtain ⟨W, hW⟩ : ∃ W, W = W' \ U := ⟨_, rfl⟩
  have Wc : W.card + U.card = W'.card := by rw [hW]; exact Finset.card_sdiff_add_card_eq_card Us
  have Ws : W ⊆ W' := by rw [hW]; exact Finset.sdiff_subset
  have UW : ∀ z ∈ U, z ∉ W := fun z hz h => by
    rw [hW] at h
    exact (Finset.mem_sdiff.mp h).2 hz
  have tam : ∀ U' ⊆ W', W'.card / 2 ≤ U'.card →
      ((T \ E i) ∪ (W' \ U')).card ≤ T.card + Y.card - ((T ∩ E i).card + Y.card) / 2 := by
    intro U' h c
    have h1 := Finset.card_union_le (T \ E i) (W' \ U')
    have h2 := Finset.card_sdiff_add_card_eq_card h
    have h3 := Finset.card_sdiff_add_card_inter T (E i)
    omega
  have uno : IsTransversal H ((T \ E i) ∪ (W' \ U)) ∨ IsTransversal H ((T \ E i) ∪ (W' \ W)) := by
    by_contra h
    simp only [not_or, IsTransversal] at h
    push Not at h
    obtain ⟨⟨F, FH, Fd⟩, G, GH, Gd⟩ := h
    have K : ∀ j, Function.update E i F j ∈ H := fun j => by
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact FH
      · rw [Function.update_of_ne hj]; exact EH j
    obtain ⟨x, y, c⟩ := dos_puntos H p7 (Fin.cons G (Function.update E i F)) (Fin.cases GH K)
    have cG : x ∈ G ∨ y ∈ G := by simpa using c 0
    have cF : x ∈ F ∨ y ∈ F := by
      have := c i.succ
      simpa using this
    have cE : ∀ j, j ≠ i → x ∈ E j ∨ y ∈ E j := fun j hj => by
      have := c j.succ
      rwa [Fin.cons_succ, Function.update_of_ne hj] at this
    -- cobertura de las cinco
    obtain ⟨cov, hcov⟩ : ∃ cov : V → Finset (Fin 6),
        cov = fun z => (Finset.univ.filter (fun j => z ∈ E j)).erase i := ⟨_, rfl⟩
    have cinco : 5 ≤ (cov x).card + (cov y).card := by
      have h1 : Finset.univ.erase i ⊆ cov x ∪ cov y := fun j hj => by
        have hj' := (Finset.mem_erase.mp hj).1
        rw [hcov, Finset.mem_union]
        rcases cE j hj' with h | h
        · exact Or.inl (Finset.mem_erase.mpr ⟨hj', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
        · exact Or.inr (Finset.mem_erase.mpr ⟨hj', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
      have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
    have tres : ∀ z, (cov z).card ≤ 3 := fun z => by
      rw [hcov]
      exact (Finset.card_erase_le).trans (deg z)
    -- un punto de una arista que evita `(T ∖ E i) ∪ (W' ∖ U')` cubre a lo sumo dos de las cinco
    have evita : ∀ z, z ∉ T \ E i → (z ∈ W' → (cov z).card ≤ 2) ∧
        (z ∉ W' → (cov z).card ≤ 1) := by
      intro z zT
      have le : (cov z).card ≤ grado E z := by rw [hcov]; exact Finset.card_erase_le
      have dz := deg z
      have enT : grado E z = 3 → z ∈ E i := fun g3 => by
        by_contra h
        exact zT (Finset.mem_sdiff.mpr ⟨(mT z).mpr g3, h⟩)
      have c2 : grado E z = 3 → (cov z).card = 2 := fun g3 => by
        have mi : i ∈ Finset.univ.filter (fun j => z ∈ E j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, enT g3⟩
        rw [hcov]
        dsimp only
        rw [Finset.card_erase_of_mem mi]
        change grado E z - 1 = 2
        omega
      constructor
      · intro _
        by_cases g3 : grado E z = 3
        · exact (c2 g3).le
        · omega
      · intro nW
        have g3 : grado E z ≠ 3 := fun g3 => nW (by
          rw [hW']
          exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(mT z).mpr g3, enT g3⟩))
        have g2 : grado E z ≠ 2 := fun g2 => nW (by
          rw [hW']
          exact Finset.mem_union_right _ ((mY z).mpr g2))
        omega
    have punto : ∀ U' : Finset V, ∀ z, z ∉ (T \ E i) ∪ (W' \ U') →
        (cov z).card ≤ 2 ∧ (z ∉ U' → (cov z).card ≤ 1) := by
      intro U' z hz
      rw [Finset.mem_union, not_or, Finset.mem_sdiff (s := W'), not_and, not_not] at hz
      obtain ⟨zT, zW⟩ := hz
      obtain ⟨a, b⟩ := evita z zT
      by_cases h : z ∈ W'
      · exact ⟨a h, fun n => absurd (zW h) n⟩
      · exact ⟨(b h).trans (by omega), fun _ => b h⟩
    have eF : ∀ z ∈ F, (cov z).card ≤ 2 ∧ (z ∉ U → (cov z).card ≤ 1) := fun z hz =>
      punto U z (fun h => Fd z h hz)
    have eG : ∀ z ∈ G, (cov z).card ≤ 2 ∧ (z ∉ W → (cov z).card ≤ 1) := fun z hz =>
      punto W z (fun h => Gd z h hz)
    have doble : ∀ z ∈ F, z ∈ G → (cov z).card ≤ 1 := by
      intro z zF zG
      by_cases h : z ∈ U
      · exact (eG z zG).2 (UW z h)
      · exact (eF z zF).2 h
    have tx := tres x
    have ty := tres y
    rcases cF with f | f <;> rcases cG with g | g
    · have := doble x f g; omega
    · have := (eF x f).1; have := (eG y g).1; omega
    · have := (eF y f).1; have := (eG x g).1; omega
    · have := doble y f g; omega
  rcases uno with h | h
  · exact (tau_le_card h).trans (tam U Us (by omega))
  · exact (tau_le_card h).trans (tam W Ws (by omega))

/-- Alguna de las seis aristas tiene al menos la mitad de `T`. -/
theorem hexagono_mitad (E : Fin 6 → Finset V) :
    ∃ i, (puntosT E).card ≤ 2 * (puntosT E ∩ E i).card := by
  obtain ⟨T, hT⟩ : ∃ T, T = puntosT E := ⟨_, rfl⟩
  rw [← hT]
  have mT : ∀ x, x ∈ T → grado E x = 3 := fun x h => by
    rw [hT] at h
    exact (Finset.mem_filter.mp h).2
  have suma : ∑ i, (T ∩ E i).card = 3 * T.card := by
    have h1 : ∀ i, (T ∩ E i).card = ∑ x ∈ T, if x ∈ E i then 1 else 0 := fun i => by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id]
    simp only [h1]
    rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    exact mT x hx
  by_contra h
  push Not at h
  have : ∑ i : Fin 6, 2 * (T ∩ E i).card < ∑ _i : Fin 6, T.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
  rw [← Finset.mul_sum, suma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at this
  omega

/-- Forma sin elegir arista: `τ(H) ≤ 3|T|/4 + |Y₂|/2 + 1/2`. -/
theorem hexagono_G2_cota (H : Finset (Finset V)) (p7 : P7 H) (E : Fin 6 → Finset V)
    (EH : ∀ i, E i ∈ H) (deg : ∀ x, grado E x ≤ 3) :
    4 * tau H ≤ 3 * (puntosT E).card + 2 * (puntosY2 E).card + 2 := by
  obtain ⟨i, hi⟩ := hexagono_mitad E
  have h := hexagono_G2 H p7 E EH deg i
  have := Finset.card_le_card (Finset.inter_subset_left (s₁ := puntosT E) (s₂ := E i))
  omega

/-- **Codex 042.** Si fuera de `T` el grado es `≤ 1`: `τ(H) ≤ |T| − ⌊⌈|T|/2⌉/2⌋`, y en particular
`4 τ(H) ≤ 3|T| + 2`. -/
theorem hexagono_042 (H : Finset (Finset V)) (p7 : P7 H) (E : Fin 6 → Finset V) (EH : ∀ i, E i ∈ H)
    (T : Finset V) (dentro : ∀ x ∈ T, grado E x = 3) (fuera : ∀ x, x ∉ T → grado E x ≤ 1) :
    tau H ≤ T.card - (T.card + 1) / 2 / 2 ∧ 4 * tau H ≤ 3 * T.card + 2 := by
  have deg : ∀ x, grado E x ≤ 3 := fun x => by
    by_cases h : x ∈ T
    · exact (dentro x h).le
    · exact (fuera x h).trans (by norm_num)
  have hT : puntosT E = T := by
    ext x
    simp only [puntosT, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ?_, dentro x⟩
    by_contra hn
    have := fuera x hn
    omega
  have hY : puntosY2 E = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun x _ h => ?_
    by_cases hx : x ∈ T
    · have := dentro x hx
      omega
    · have := fuera x hx
      omega
  obtain ⟨i, hi⟩ := hexagono_mitad E
  have h := hexagono_G2 H p7 E EH deg i
  have le := Finset.card_le_card (Finset.inter_subset_left (s₁ := puntosT E) (s₂ := E i))
  rw [hT] at h hi le
  rw [hY, Finset.card_empty, Nat.add_zero, Nat.add_zero] at h
  exact ⟨by omega, by omega⟩

/-- **No vacuidad:** dos aristas disjuntas repetidas tres veces; `T` = los cuatro puntos. -/
theorem hexagono_no_vacio : ∃ (H : Finset (Finset (Fin 4))) (E : Fin 6 → Finset (Fin 4)),
    P7 H ∧ (∀ i, E i ∈ H) ∧ (∀ x ∈ (Finset.univ : Finset (Fin 4)), grado E x = 3) ∧
    (puntosT' E).card = 4 ∧ tau H ≤ 4 - (4 + 1) / 2 / 2 := by
  obtain ⟨H, hH⟩ : ∃ H : Finset (Finset (Fin 4)), H = {{0, 1}, {2, 3}} := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Fin 6 → Finset (Fin 4),
      E = ![{0, 1}, {0, 1}, {0, 1}, {2, 3}, {2, 3}, {2, 3}] := ⟨_, rfl⟩
  have p7 : P7 H := by
    intro S hS _
    refine ⟨{0, 2}, by decide, fun F hF => ?_⟩
    have := hS hF
    rw [hH, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
  have EH : ∀ i, E i ∈ H := by rw [hE, hH]; decide +kernel
  have g : ∀ x ∈ (Finset.univ : Finset (Fin 4)), grado E x = 3 := by
    unfold grado; rw [hE]; decide +kernel
  have t' : (puntosT' E).card = 4 := by unfold puntosT' grado; rw [hE]; decide +kernel
  exact ⟨H, E, p7, EH, g, t',
    (hexagono_042 H p7 E EH Finset.univ g (fun x h => absurd (Finset.mem_univ x) h)).1⟩

end Erdos644
