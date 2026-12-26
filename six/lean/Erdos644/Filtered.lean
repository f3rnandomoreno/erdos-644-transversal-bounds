import Erdos644.Hexagono

/-! Two replies after dropping one of six edges. -/
namespace Erdos644.Filtered

variable {V : Type*} [DecidableEq V]

/-- Positions containing x after deletion of i. -/
def positions (E : Fin 6 → Finset V) (i : Fin 6) (x : V) : Finset (Fin 6) :=
  (Finset.univ.erase i).filter fun j => x ∈ E j

theorem restore (E : Fin 6 → Finset V) (i : Fin 6) (x : V) :
    (positions E i x).card + (if x ∈ E i then 1 else 0) = grado E x := by
  rw [positions, Finset.filter_erase, grado]
  split
  · exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩)
  · rw [Finset.erase_eq_of_notMem, Nat.add_zero]
    simpa

variable [Fintype V]

/-- Endpoints with d retained positions and an actual partner covering the rest. -/
def endpoints (E : Fin 6 → Finset V) (i : Fin 6) (d : ℕ) : Finset V :=
  Finset.univ.filter fun x => (positions E i x).card = d ∧
    ∃ y : V, ∀ j ∈ Finset.univ.erase i, x ∈ E j ∨ y ∈ E j

abbrev A (E : Fin 6 → Finset V) (i : Fin 6) := endpoints E i 3
abbrev C (E : Fin 6 → Finset V) (i : Fin 6) := endpoints E i 2

theorem filtered_bound (H : Finset (Finset V)) (p7 : P7 H)
    (E : Fin 6 → Finset V) (EH : ∀ i, E i ∈ H) (deg : ∀ x, grado E x ≤ 3) (i : Fin 6) :
    tau H ≤ (A E i).card + ((C E i).card + 1) / 2 := by
  obtain ⟨U, hU, hc⟩ := Finset.exists_subset_card_eq
    (s := C E i) (n := (C E i).card / 2) (by omega)
  have hc' := Finset.card_sdiff_add_card_eq_card hU
  by_contra ht
  have h₁ := Finset.card_union_le (A E i) U
  have h₂ := Finset.card_union_le (A E i) (C E i \ U)
  obtain ⟨F, hF, f⟩ := exists_reply (H := H) (S := A E i ∪ U) (by omega)
  obtain ⟨G, hG, g⟩ := exists_reply (H := H) (S := A E i ∪ (C E i \ U)) (by omega)
  have hE : ∀ j, Function.update E i F j ∈ H := by
    intro j
    by_cases hj : j = i
    · simpa [hj] using hF
    · rw [Function.update_of_ne hj]
      exact EH j
  obtain ⟨x, y, h⟩ := dos_puntos H p7 (Fin.cons G (Function.update E i F)) (Fin.cases hG hE)
  have hG' : x ∈ G ∨ y ∈ G := h 0
  have hF' : x ∈ F ∨ y ∈ F := by simpa using h i.succ
  have pair : ∀ j ∈ Finset.univ.erase i, x ∈ E j ∨ y ∈ E j := fun j hj => by
    simpa only [Fin.cons_succ, Function.update_of_ne (Finset.mem_erase.mp hj).1] using h j.succ
  have sub : Finset.univ.erase i ⊆ positions E i x ∪ positions E i y := by
    intro j hj
    rcases pair j hj with a | b
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, a⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, b⟩)
  have five := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at five
  have memX : ∀ d, (positions E i x).card = d → x ∈ endpoints E i d :=
    fun _ e => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, y, pair⟩
  have memY : ∀ d, (positions E i y).card = d → y ∈ endpoints E i d :=
    fun _ e => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, x, fun j hj => (pair j hj).symm⟩
  have dx := restore E i x
  have dy := restore E i y
  have gx := deg x
  have gy := deg y
  have forced : ∀ z, (∀ d, (positions E i z).card = d → z ∈ endpoints E i d) →
      z ∈ F ∨ z ∈ G → (positions E i z).card ≠ 3 := by
    intro z hz hFG h3
    have hzA : z ∈ A E i := hz 3 h3
    rcases hFG with a | b
    · exact Finset.disjoint_left.mp f a (Finset.mem_union_left _ hzA)
    · exact Finset.disjoint_left.mp g b (Finset.mem_union_left _ hzA)
  have both : ∀ z ∈ F, z ∈ G → z ∉ C E i := by
    intro z a b hz
    have nu : z ∉ U := fun u => Finset.disjoint_left.mp f a (Finset.mem_union_right _ u)
    exact Finset.disjoint_left.mp g b (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, nu⟩))
  rcases hF' with a | a <;> rcases hG' with b | b
  · have := forced x memX (.inl a)
    exact both x a b (memX 2 (by omega))
  · have := forced x memX (.inl a)
    have := forced y memY (.inr b)
    omega
  · have := forced y memY (.inl a)
    have := forced x memX (.inr b)
    omega
  · have := forced y memY (.inl a)
    exact both y a b (memY 2 (by omega))

theorem restore_bound (E : Fin 6 → Finset V) (deg : ∀ x, grado E x ≤ 3) (i : Fin 6) :
    (A E i).card + ((C E i).card + 1) / 2 ≤
      (puntosT E \ E i).card + ((puntosT E ∩ E i).card + (puntosY2 E \ E i).card + 1) / 2 := by
  have a : A E i ⊆ puntosT E \ E i := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2.1
    have r := restore E i x
    have g := deg x
    simp only [Finset.mem_sdiff, puntosT, Finset.mem_filter, Finset.mem_univ, true_and]
    split at r <;> first | omega | exact ⟨by omega, by assumption⟩
  have c : C E i ⊆ (puntosT E ∩ E i) ∪ (puntosY2 E \ E i) := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2.1
    have r := restore E i x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, puntosT, puntosY2,
      Finset.mem_filter, Finset.mem_univ, true_and]
    split at r
    · exact Or.inl ⟨by omega, by assumption⟩
    · exact Or.inr ⟨by omega, by assumption⟩
  have := Finset.card_le_card a
  have := (Finset.card_le_card c).trans (Finset.card_union_le _ _)
  omega

/-- The number of indices for which the unfiltered half requires rounding up. -/
def oddCount (E : Fin 6 → Finset V) : ℕ :=
  (Finset.univ.filter fun i =>
    ((puntosT E ∩ E i).card + (puntosY2 E \ E i).card) % 2 = 1).card

theorem oddCount_le (E : Fin 6 → Finset V) : oddCount E ≤ 6 := by
  unfold oddCount
  exact (Finset.card_filter_le _ _).trans (by simp)

omit [Fintype V] in
private theorem sum_inter (E : Fin 6 → Finset V) (S : Finset V) (d : ℕ)
    (h : ∀ x ∈ S, grado E x = d) : ∑ i, (S ∩ E i).card = d * S.card := by
  have count : ∀ i, (S ∩ E i).card = ∑ x ∈ S, if x ∈ E i then 1 else 0 := fun i => by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id]
  simp only [count]
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_boole, Nat.cast_id]
  exact h x hx

theorem parity_bound (H : Finset (Finset V)) (p7 : P7 H)
    (E : Fin 6 → Finset V) (EH : ∀ i, E i ∈ H) (deg : ∀ x, grado E x ≤ 3) :
    12 * tau H ≤ 9 * (puntosT E).card + 4 * (puntosY2 E).card + oddCount E := by
  have sT := sum_inter E (puntosT E) 3 (fun _ hx => (Finset.mem_filter.mp hx).2)
  have sY := sum_inter E (puntosY2 E) 2 (fun _ hx => (Finset.mem_filter.mp hx).2)
  have each : ∀ i, 2 * tau H + (puntosT E ∩ E i).card + (puntosY2 E ∩ E i).card ≤
      2 * (puntosT E).card + (puntosY2 E).card +
      (if ((puntosT E ∩ E i).card + (puntosY2 E \ E i).card) % 2 = 1 then 1 else 0) := by
    intro i
    have := (filtered_bound H p7 E EH deg i).trans (restore_bound E deg i)
    have := Finset.card_sdiff_add_card_inter (puntosT E) (E i)
    have := Finset.card_sdiff_add_card_inter (puntosY2 E) (E i)
    split <;> omega
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, sT, sY, Finset.sum_boole, Nat.cast_id] at total
  unfold oddCount
  omega

theorem union_bound (H : Finset (Finset V)) (p7 : P7 H)
    (E : Fin 6 → Finset V) (EH : ∀ i, E i ∈ H) (deg : ∀ x, grado E x ≤ 3)
    (k : ℕ) (hk : ∀ i, (E i).card ≤ k) :
    9 * (Finset.univ.biUnion E).card + 24 * tau H + (puntosY2 E).card ≤
      54 * k + 2 * oddCount E := by
  have g := parity_bound H p7 E EH deg
  let U := Finset.univ.biUnion E
  have sums : ∑ x ∈ U, grado E x = ∑ i, (E i).card := by
    have count : ∀ i, (E i).card = ∑ x ∈ U, if x ∈ E i then 1 else 0 := by
      intro i
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id, Finset.inter_eq_right.mpr]
      exact Finset.subset_biUnion_of_mem E (Finset.mem_univ i)
    simp only [count]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    rfl
  have pos : ∀ x, x ∈ U ↔ 0 < grado E x := by
    intro x
    simp [U, grado, Finset.card_pos, Finset.Nonempty]
  have subT : U ∩ puntosT E = puntosT E := Finset.inter_eq_right.mpr fun x hx =>
    (pos x).mpr (by rw [(Finset.mem_filter.mp hx).2]; omega)
  have subY : U ∩ puntosY2 E = puntosY2 E := Finset.inter_eq_right.mpr fun x hx =>
    (pos x).mpr (by rw [(Finset.mem_filter.mp hx).2]; omega)
  have point : ∀ x ∈ U, 1 + (if x ∈ puntosY2 E then 1 else 0) +
      2 * (if x ∈ puntosT E then 1 else 0) = grado E x := by
    intro x hx
    have := (pos x).mp hx
    have := deg x
    simp only [puntosT, puntosY2, Finset.mem_filter, Finset.mem_univ, true_and]
    split <;> split <;> omega
  have total := Finset.sum_congr rfl point
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
    subY, subT, sums, Finset.sum_const, smul_eq_mul, Nat.cast_id, Nat.cast_id] at total
  have le : ∑ i, (E i).card ≤ 6 * k := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hk i
  change 9 * U.card + _ + _ ≤ _
  omega

#print axioms filtered_bound
#print axioms restore_bound
#print axioms oddCount_le
#print axioms parity_bound
#print axioms union_bound

end Erdos644.Filtered
