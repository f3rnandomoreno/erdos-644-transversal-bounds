import Erdos644.Hexagono

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos644

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **G2′ con la arista `E i` borrada.** -/
theorem G2prima_i (H : Finset (Finset V)) (p7 : P7 H) (E : Fin 6 → Finset V) (EH : ∀ i, E i ∈ H)
    (deg : ∀ x, grado E x ≤ 3) (i : Fin 6) :
    tau H ≤ (puntosT E \ E i).card +
      ((puntosT E ∩ E i).card + (puntosY2 E \ E i).card + 1) / 2 := by
  obtain ⟨T, hT⟩ : ∃ T, T = puntosT E := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = puntosY2 E := ⟨_, rfl⟩
  rw [← hT, ← hY]
  have mT : ∀ x, x ∈ T ↔ grado E x = 3 := fun x => by rw [hT]; simp [puntosT]
  have mY : ∀ x, x ∈ Y ↔ grado E x = 2 := fun x => by rw [hY]; simp [puntosY2]
  obtain ⟨W', hW'⟩ : ∃ W', W' = (T ∩ E i) ∪ (Y \ E i) := ⟨_, rfl⟩
  have W'c : W'.card = (T ∩ E i).card + (Y \ E i).card := by
    rw [hW']
    refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hy => ?_)
    have h3 := (mT x).mp (Finset.mem_inter.mp hx).1
    have h2 := (mY x).mp (Finset.mem_sdiff.mp hy).1
    omega
  obtain ⟨U, Us, Uc⟩ := Finset.exists_subset_card_eq (s := W') (n := W'.card / 2) (by omega)
  have Wc := Finset.card_sdiff_add_card_eq_card Us
  have SU : ((T \ E i) ∪ U).card ≤ (T \ E i).card + W'.card / 2 :=
    (Finset.card_union_le _ _).trans (by omega)
  have SW : ((T \ E i) ∪ (W' \ U)).card ≤ (T \ E i).card + (W'.card + 1) / 2 :=
    (Finset.card_union_le _ _).trans (by omega)
  by_contra no
  obtain ⟨F, FH, Fd⟩ := exists_reply (H := H) (S := (T \ E i) ∪ U) (by omega)
  obtain ⟨G, GH, Gd⟩ := exists_reply (H := H) (S := (T \ E i) ∪ (W' \ U)) (by omega)
  have K : ∀ j, Function.update E i F j ∈ H := fun j => by
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact FH
    · rw [Function.update_of_ne hj]; exact EH j
  obtain ⟨x, y, c⟩ := dos_puntos H p7 (Fin.cons G (Function.update E i F)) (Fin.cases GH K)
  have cG : x ∈ G ∨ y ∈ G := c 0
  have cF : x ∈ F ∨ y ∈ F := by
    have := c i.succ
    simpa only [Fin.cons_succ, Function.update_self] using this
  have c5 : ∀ j ∈ Finset.univ.erase i, x ∈ E j ∨ y ∈ E j := fun j hj => by
    have := c j.succ
    simpa only [Fin.cons_succ, Function.update_of_ne (Finset.mem_erase.mp hj).1] using this
  -- grado en las cinco aristas restantes
  obtain ⟨d, hd⟩ : ∃ d : V → ℕ, d = fun z => ((Finset.univ.erase i).filter (fun j => z ∈ E j)).card :=
    ⟨_, rfl⟩
  have d5 : ∀ z, d z + (if z ∈ E i then 1 else 0) = grado E z := fun z => by
    have e : (Finset.univ.erase i).filter (fun j => z ∈ E j) =
        (Finset.univ.filter (fun j => z ∈ E j)).erase i := Finset.filter_erase _ _ _
    rw [hd]; simp only [e, grado]
    split
    · exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩)
    · rw [Finset.erase_eq_of_notMem, Nat.add_zero]
      simpa
  have suma : 5 ≤ d x + d y := by
    have h5 : (Finset.univ.erase i : Finset (Fin 6)).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have sub : Finset.univ.erase i ⊆ (Finset.univ.erase i).filter (fun j => x ∈ E j) ∪
        (Finset.univ.erase i).filter (fun j => y ∈ E j) := fun j hj => by
      rcases c5 j hj with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h⟩)
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [hd]; simp only; omega
  have d3 : ∀ z, d z ≤ 3 := fun z => by
    have := d5 z; have := deg z; split at * <;> omega
  have d2 : ∀ z, z ∉ T \ E i → d z ≤ 2 := fun z hz => by
    have h := d5 z
    have := deg z
    by_cases hi : z ∈ E i
    · rw [if_pos hi] at h; omega
    · rw [if_neg hi] at h
      have : grado E z ≠ 3 := fun g => hz (Finset.mem_sdiff.mpr ⟨(mT z).mpr g, hi⟩)
      omega
  have d1 : ∀ z, z ∉ T \ E i → z ∉ W' → d z ≤ 1 := fun z hz hw => by
    have h := d5 z
    have := deg z
    by_cases hi : z ∈ E i
    · rw [if_pos hi] at h
      have : grado E z ≠ 3 := fun g => hw (by
        rw [hW']; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(mT z).mpr g, hi⟩))
      omega
    · rw [if_neg hi] at h
      have : grado E z ≠ 3 := fun g => hz (Finset.mem_sdiff.mpr ⟨(mT z).mpr g, hi⟩)
      have : grado E z ≠ 2 := fun g => hw (by
        rw [hW']; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(mY z).mpr g, hi⟩))
      omega
  have nF : ∀ z ∈ F, z ∉ T \ E i ∧ z ∉ U := fun z hz =>
    ⟨fun h => Finset.disjoint_left.mp Fd hz (Finset.mem_union_left _ h),
      fun h => Finset.disjoint_left.mp Fd hz (Finset.mem_union_right _ h)⟩
  have nG : ∀ z ∈ G, z ∉ T \ E i ∧ z ∉ W' \ U := fun z hz =>
    ⟨fun h => Finset.disjoint_left.mp Gd hz (Finset.mem_union_left _ h),
      fun h => Finset.disjoint_left.mp Gd hz (Finset.mem_union_right _ h)⟩
  have doble : ∀ z, z ∈ F → z ∈ G → d z ≤ 1 := fun z f g =>
    d1 z (nF z f).1 fun h => (nG z g).2 (Finset.mem_sdiff.mpr ⟨h, (nF z f).2⟩)
  rcases cF with f | f <;> rcases cG with g | g
  · have := doble x f g; have := d3 y; omega
  · have := d2 x (nF x f).1; have := d2 y (nG y g).1; omega
  · have := d2 y (nF y f).1; have := d2 x (nG x g).1; omega
  · have := doble y f g; have := d3 x; omega

/-- `∑ᵢ |S ∩ E i| = d |S|` si todo punto de `S` tiene grado `d`. -/
lemma suma_inter (E : Fin 6 → Finset V) (S : Finset V) (d : ℕ) (h : ∀ x ∈ S, grado E x = d) :
    ∑ i, (S ∩ E i).card = d * S.card := by
  have h1 : ∀ i, (S ∩ E i).card = ∑ x ∈ S, if x ∈ E i then 1 else 0 := fun i => by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id]
  simp only [h1]
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_boole, Nat.cast_id]
  exact h x hx

/-- **Lema G2′:** `τ ≤ 3|T|/4 + |Y₂|/3 + 1/2`. -/
theorem G2prima (H : Finset (Finset V)) (p7 : P7 H) (E : Fin 6 → Finset V) (EH : ∀ i, E i ∈ H)
    (deg : ∀ x, grado E x ≤ 3) :
    12 * tau H ≤ 9 * (puntosT E).card + 4 * (puntosY2 E).card + 6 := by
  have sT := suma_inter E (puntosT E) 3 (fun x hx => (Finset.mem_filter.mp hx).2)
  have sY := suma_inter E (puntosY2 E) 2 (fun x hx => (Finset.mem_filter.mp hx).2)
  have h : ∀ i, 2 * tau H + (puntosT E ∩ E i).card + (puntosY2 E ∩ E i).card ≤
      2 * (puntosT E).card + (puntosY2 E).card + 1 := fun i => by
    have := G2prima_i H p7 E EH deg i
    have := Finset.card_sdiff_add_card_inter (puntosT E) (E i)
    have := Finset.card_sdiff_add_card_inter (puntosY2 E) (E i)
    omega
  have := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, sT, sY] at this
  omega

/-- **Corolario (unión):** con aristas de `≤ k` puntos, `3 |⋃ E i| + 8 τ ≤ 18 k + 4`. -/
theorem G2prima_union (H : Finset (Finset V)) (p7 : P7 H) (E : Fin 6 → Finset V) (EH : ∀ i, E i ∈ H)
    (deg : ∀ x, grado E x ≤ 3) (k : ℕ) (hk : ∀ i, (E i).card ≤ k) :
    3 * (Finset.univ.biUnion E).card + 8 * tau H ≤ 18 * k + 4 := by
  have g := G2prima H p7 E EH deg
  obtain ⟨A, hA⟩ : ∃ A, A = Finset.univ.biUnion E := ⟨_, rfl⟩
  rw [← hA]
  have en : ∀ x, 0 < grado E x → x ∈ A := fun x h => by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h
    rw [hA]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have TA : A ∩ puntosT E = puntosT E := Finset.inter_eq_right.mpr fun x hx => en x (by
    rw [(Finset.mem_filter.mp hx).2]; omega)
  have YA : A ∩ puntosY2 E = puntosY2 E := Finset.inter_eq_right.mpr fun x hx => en x (by
    rw [(Finset.mem_filter.mp hx).2]; omega)
  have punto : ∀ x ∈ A, 3 + 6 * (if x ∈ puntosT E then 1 else 0) +
      3 * (if x ∈ puntosY2 E then 1 else 0) = 3 * grado E x := fun x hx => by
    have p : 0 < grado E x := by
      rw [hA] at hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have := deg x
    simp only [puntosT, puntosY2, Finset.mem_filter, Finset.mem_univ, true_and]
    split <;> split <;> omega
  have sg : ∑ x ∈ A, grado E x = ∑ i, (E i).card := by
    have h1 : ∀ i, (E i).card = ∑ x ∈ A, if x ∈ E i then 1 else 0 := fun i => by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id, Finset.inter_eq_right.mpr]
      rw [hA]
      exact Finset.subset_biUnion_of_mem E (Finset.mem_univ i)
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    rfl
  have le : ∑ i, (E i).card ≤ 6 * k := by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => hk i
    simpa using this
  have total := Finset.sum_congr rfl punto
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.filter_mem_eq_inter, TA, YA, sg, Finset.sum_const, smul_eq_mul, Nat.cast_id,
    Nat.cast_id] at total
  omega

/-- **No vacuidad:** las seis ternas cíclicas sobre 6 puntos (`T` = todo, grado 3), `H` = esas seis. -/
theorem G2prima_no_vacio : ∃ (H : Finset (Finset (Fin 6))) (E : Fin 6 → Finset (Fin 6)),
    P7 H ∧ (∀ i, E i ∈ H) ∧ (∀ x, grado E x ≤ 3) ∧ (puntosT E).card = 6 ∧
    (puntosY2 E).card = 0 ∧ 12 * tau H ≤ 9 * 6 + 4 * 0 + 6 := by
  obtain ⟨E, hE⟩ : ∃ E : Fin 6 → Finset (Fin 6),
      E = ![{0, 5, 4}, {1, 0, 5}, {2, 1, 0}, {3, 2, 1}, {4, 3, 2}, {5, 4, 3}] := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Finset (Finset (Fin 6)), H = Finset.univ.image E := ⟨_, rfl⟩
  have EH : ∀ i, E i ∈ H := fun i => by rw [hH]; exact Finset.mem_image_of_mem E (Finset.mem_univ i)
  have p7 : P7 H := by
    intro S hS _
    refine ⟨{0, 3}, by decide, fun F hF => ?_⟩
    have h := hS hF
    rw [hH, Finset.mem_image] at h
    obtain ⟨i, _, rfl⟩ := h
    have : ∀ i : Fin 6, ∃ x ∈ ({0, 3} : Finset (Fin 6)), x ∈ E i := by rw [hE]; decide +kernel
    exact this i
  have deg : ∀ x, grado E x ≤ 3 := by unfold grado; rw [hE]; decide +kernel
  have T6 : (puntosT E).card = 6 := by unfold puntosT grado; rw [hE]; decide +kernel
  have Y0 : (puntosY2 E).card = 0 := by unfold puntosY2 grado; rw [hE]; decide +kernel
  have := G2prima H p7 E EH deg
  rw [T6, Y0] at this
  exact ⟨H, E, p7, EH, deg, T6, Y0, this⟩

end Erdos644
