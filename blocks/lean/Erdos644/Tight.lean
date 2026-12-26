import Erdos644.Saturacion

/-! Rounding the four replies for an empty triple.
The larger halves never occur all together. Each query therefore costs
at most the floor of half the union size plus one. -/

namespace Erdos644

variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 1000000 in
/-- Three actual edges with empty intersection give a floor bound on the transversal number. -/
theorem terna_vacia_floor (H : Finset (Finset V)) (p7 : P7 H) (A B C : Finset V) (hA : A ∈ H) (hB : B ∈ H)
    (hC : C ∈ H) (vac : A ∩ B ∩ C = ∅) : tau H ≤ (A ∪ B ∪ C).card / 2 + 1 := by
  by_contra big
  have nt : ∀ v, v ∈ A → v ∈ B → v ∈ C → False := fun v a b' c => by
    have : v ∈ A ∩ B ∩ C := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨a, b'⟩, c⟩
    rw [vac] at this
    exact Finset.notMem_empty _ this
  -- Large and small halves of `A∖C`, `C∖B`, `B∖A`
  have half : ∀ S : Finset V, ∃ P Q : Finset V, P ∪ Q = S ∧ P.card = (S.card + 1) / 2
      ∧ Q.card = S.card / 2 := fun S => by
    obtain ⟨P, PS, Pc⟩ := Finset.exists_subset_card_eq (s := S) (n := (S.card + 1) / 2) (by omega)
    refine ⟨P, S \ P, Finset.union_sdiff_of_subset PS, Pc, ?_⟩
    rw [Finset.card_sdiff_of_subset PS]
    omega
  obtain ⟨P1, Q1, u1, p1, q1⟩ := half (A \ C)
  obtain ⟨P2, Q2, u2, p2, q2⟩ := half (C \ B)
  obtain ⟨P3, Q3, u3, p3, q3⟩ := half (B \ A)
  have parts : (A \ C).card + (C \ B).card + (B \ A).card ≤ (A ∪ B ∪ C).card := by
    have d12 : Disjoint (A \ C) (C \ B) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have d123 : Disjoint (A \ C ∪ C \ B) (B \ A) := Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨vB, vA⟩ := Finset.mem_sdiff.mp h2
      rcases Finset.mem_union.mp h1 with h | h
      · exact vA (Finset.mem_sdiff.mp h).1
      · exact (Finset.mem_sdiff.mp h).2 vB
    rw [← Finset.card_union_of_disjoint d12, ← Finset.card_union_of_disjoint d123]
    refine Finset.card_le_card fun v hv => ?_
    simp only [Finset.mem_union, Finset.mem_sdiff] at hv ⊢
    tauto
  -- Only two large halves at most occur in any one query.
  have three : ∀ X Y Z : Finset V, 2 * (X.card + Y.card + Z.card) ≤
      (A ∪ B ∪ C).card + 2 → (X ∪ Y ∪ Z).card < tau H := by
    intro X Y Z h
    have := Finset.card_union_le (X ∪ Y) Z
    have := Finset.card_union_le X Y
    omega
  obtain ⟨F2, F2H, d2⟩ := exists_reply (H := H) (three P1 P2 Q3 (by omega))
  obtain ⟨F4, F4H, d4⟩ := exists_reply (H := H) (three Q1 P2 P3 (by omega))
  obtain ⟨F5, F5H, d5⟩ := exists_reply (H := H) (three P1 Q2 P3 (by omega))
  obtain ⟨F6, F6H, d6⟩ := exists_reply (H := H) (three Q1 Q2 Q3 (by omega))
  -- A line of omitted positions for each point
  obtain ⟨L, hL⟩ : ∃ L : V → Fin 7, L = fun v =>
      if v ∈ P1 then 2 else if v ∈ Q1 then 3 else if v ∈ P2 then 1 else if v ∈ Q2 then 5
      else if v ∈ P3 then 4 else if v ∈ Q3 then 6 else 0 := ⟨_, rfl⟩
  have av : ∀ i v, i ∈ fl (L v) → v ∉ (![A, B, F2, C, F4, F5, F6] : Fin 7 → Finset V) i := by
    intro i v
    have s1 : v ∈ P1 ∨ v ∈ Q1 → v ∈ A ∧ v ∉ C := fun h =>
      Finset.mem_sdiff.mp (u1 ▸ Finset.mem_union.mpr h)
    have s2 : v ∈ P2 ∨ v ∈ Q2 → v ∈ C ∧ v ∉ B := fun h =>
      Finset.mem_sdiff.mp (u2 ▸ Finset.mem_union.mpr h)
    have s3 : v ∈ P3 ∨ v ∈ Q3 → v ∈ B ∧ v ∉ A := fun h =>
      Finset.mem_sdiff.mp (u3 ▸ Finset.mem_union.mpr h)
    have no : ∀ (F X Y Z : Finset V), Disjoint F (X ∪ Y ∪ Z) → v ∈ X ∨ v ∈ Y ∨ v ∈ Z → v ∉ F :=
      fun F X Y Z d h hF => Finset.disjoint_left.mp d hF (by
        simp only [Finset.mem_union]; tauto)
    have out : v ∉ P1 → v ∉ Q1 → v ∉ P2 → v ∉ Q2 → v ∉ P3 → v ∉ Q3 → v ∉ A ∧ v ∉ B ∧ v ∉ C := by
      intro n1 n2 n3 n4 n5 n6
      have m1 : ¬ (v ∈ A ∧ v ∉ C) := fun h => by
        have : v ∈ P1 ∪ Q1 := u1.symm ▸ Finset.mem_sdiff.mpr h
        rcases Finset.mem_union.mp this with h | h
        exacts [n1 h, n2 h]
      have m2 : ¬ (v ∈ C ∧ v ∉ B) := fun h => by
        have : v ∈ P2 ∪ Q2 := u2.symm ▸ Finset.mem_sdiff.mpr h
        rcases Finset.mem_union.mp this with h | h
        exacts [n3 h, n4 h]
      have m3 : ¬ (v ∈ B ∧ v ∉ A) := fun h => by
        have : v ∈ P3 ∪ Q3 := u3.symm ▸ Finset.mem_sdiff.mpr h
        rcases Finset.mem_union.mp this with h | h
        exacts [n5 h, n6 h]
      refine ⟨fun a => ?_, fun b' => ?_, fun c => ?_⟩
      · by_cases c : v ∈ C
        · by_cases b' : v ∈ B
          exacts [nt v a b' c, m2 ⟨c, b'⟩]
        · exact m1 ⟨a, c⟩
      · by_cases a : v ∈ A
        · by_cases c : v ∈ C
          exacts [nt v a b' c, m1 ⟨a, c⟩]
        · exact m3 ⟨b', a⟩
      · by_cases b' : v ∈ B
        · by_cases a : v ∈ A
          exacts [nt v a b' c, m3 ⟨b', a⟩]
        · exact m2 ⟨c, b'⟩
    rw [hL]
    dsimp only
    split_ifs with h1 h2 h3 h4 h5 h6 <;> intro hi
    · have := s1 (Or.inl h1)
      have i3 : i = 2 ∨ i = 3 ∨ i = 5 := by revert hi; revert i; unfold fl; decide
      rcases i3 with rfl | rfl | rfl
      · exact no F2 P1 P2 Q3 d2 (Or.inl h1)
      · exact this.2
      · exact no F5 P1 Q2 P3 d5 (Or.inl h1)
    · have := s1 (Or.inr h2)
      have i3 : i = 3 ∨ i = 4 ∨ i = 6 := by revert hi; revert i; unfold fl; decide
      rcases i3 with rfl | rfl | rfl
      · exact this.2
      · exact no F4 Q1 P2 P3 d4 (Or.inl h2)
      · exact no F6 Q1 Q2 Q3 d6 (Or.inl h2)
    · have := s2 (Or.inl h3)
      have i3 : i = 1 ∨ i = 2 ∨ i = 4 := by revert hi; revert i; unfold fl; decide
      rcases i3 with rfl | rfl | rfl
      · exact this.2
      · exact no F2 P1 P2 Q3 d2 (Or.inr (Or.inl h3))
      · exact no F4 Q1 P2 P3 d4 (Or.inr (Or.inl h3))
    · have := s2 (Or.inr h4)
      have i3 : i = 5 ∨ i = 6 ∨ i = 1 := by revert hi; revert i; unfold fl; decide
      rcases i3 with rfl | rfl | rfl
      · exact no F5 P1 Q2 P3 d5 (Or.inr (Or.inl h4))
      · exact no F6 Q1 Q2 Q3 d6 (Or.inr (Or.inl h4))
      · exact this.2
    · have := s3 (Or.inl h5)
      have i3 : i = 4 ∨ i = 5 ∨ i = 0 := by revert hi; revert i; unfold fl; decide
      rcases i3 with rfl | rfl | rfl
      · exact no F4 Q1 P2 P3 d4 (Or.inr (Or.inr h5))
      · exact no F5 P1 Q2 P3 d5 (Or.inr (Or.inr h5))
      · exact this.2
    · have := s3 (Or.inr h6)
      have i3 : i = 6 ∨ i = 0 ∨ i = 2 := by revert hi; revert i; unfold fl; decide
      rcases i3 with rfl | rfl | rfl
      · exact no F6 Q1 Q2 Q3 d6 (Or.inr (Or.inr h6))
      · exact this.2
      · exact no F2 P1 P2 Q3 d2 (Or.inr (Or.inr h6))
    · have h0 := out h1 h2 h3 h4 h5 h6
      have i3 : i = 0 ∨ i = 1 ∨ i = 3 := by revert hi; revert i; unfold fl; decide
      rcases i3 with rfl | rfl | rfl
      · exact h0.1
      · exact h0.2.1
      · exact h0.2.2
  obtain ⟨x, y, c⟩ := dos_de H p7 (![A, B, F2, C, F4, F5, F6] : Fin 7 → Finset V)
    (fun i => by fin_cases i <;> assumption) (by simp)
  obtain ⟨i, hi⟩ := fl_inter (L x) (L y)
  obtain ⟨ix, iy⟩ := Finset.mem_inter.mp hi
  rcases c i with h | h
  · exact av i x ix h
  · exact av i y iy h

variable [Fintype V] {J : Type*} [Fintype J] [DecidableEq J] (b : V → J)

/-- Applying the floor bound to three copies of a block profile. -/
theorem teorema_bloques_terna_floor (H : Finset (Finset V)) (k : ℕ) (unif : IsUniform H k) (pb : PorBloques b H)
    (p7 : P7 H) : tau H ≤ max (∑ j, ((bloque b j).card + 2) / 3)
      ((3 * k + Fintype.card J) / 4 + 1) := by
  by_contra big
  rw [not_le, max_lt_iff] at big
  obtain ⟨b1, b2⟩ := big
  obtain ⟨Z, Zc, Zp⟩ := borrar b (fun j => ((bloque b j).card + 2) / 3) (fun j => by omega)
  obtain ⟨E, EH, dis⟩ := exists_reply (H := H) (S := Z) (by omega)
  have q32 : ∀ j, (3 * perfil b E j + 1) / 2 ≤ (bloque b j).card := fun j => by
    have := perfil_le_resto b E Z dis j
    have := Zp j
    omega
  choose A B C As Bs Cs Ac Bc Cc vac un using fun j => tres_copias (bloque b j) (perfil b E j) (q32 j)
  have inb : ∀ (G : J → Finset V), (∀ j, G j ⊆ bloque b j) → ∀ j, ∀ v ∈ G j, b v = j :=
    fun G h j v hv => (mem_bloque b j v).mp (h j hv)
  have mem : ∀ (G : J → Finset V), (∀ j, G j ⊆ bloque b j) → (∀ j, (G j).card = perfil b E j) →
      Finset.univ.biUnion G ∈ H := fun G h c => pb E EH _ (fun j => by
    rw [union_bloques b G (inb G h), c])
  have loc : ∀ (G : J → Finset V), (∀ j, G j ⊆ bloque b j) → ∀ v ∈ Finset.univ.biUnion G, v ∈ G (b v) :=
    fun G h v hv => by
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hv
      rwa [inb G h j v hj]
  have empty : Finset.univ.biUnion A ∩ Finset.univ.biUnion B ∩ Finset.univ.biUnion C = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
    obtain ⟨hab, hc⟩ := Finset.mem_inter.mp hv
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hab
    have : v ∈ A (b v) ∩ B (b v) ∩ C (b v) :=
      Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨loc A As v ha, loc B Bs v hb⟩, loc C Cs v hc⟩
    rw [vac] at this
    exact Finset.notMem_empty _ this
  have T := terna_vacia_floor H p7 _ _ _ (mem A As Ac) (mem B Bs Bc) (mem C Cs Cc) empty
  have U : 2 * (Finset.univ.biUnion A ∪ Finset.univ.biUnion B ∪ Finset.univ.biUnion C).card
      ≤ 3 * k + Fintype.card J := by
    have sub : Finset.univ.biUnion A ∪ Finset.univ.biUnion B ∪ Finset.univ.biUnion C
        ⊆ Finset.univ.biUnion (fun j => A j ∪ B j ∪ C j) := fun v hv => by
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with (⟨j, h⟩ | ⟨j, h⟩) | ⟨j, h⟩
      · exact ⟨j, Or.inl (Or.inl h)⟩
      · exact ⟨j, Or.inl (Or.inr h)⟩
      · exact ⟨j, Or.inr h⟩
    have s1 := (Finset.card_le_card sub).trans Finset.card_biUnion_le
    have s2 : ∑ j, 2 * (A j ∪ B j ∪ C j).card ≤ ∑ j, (3 * perfil b E j + 1) :=
      Finset.sum_le_sum fun j _ => by have := un j; omega
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← card_perfil b E, unif E EH,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at s2
    omega
  omega

/-- A consequence with a relaxed first branch. -/
theorem teorema_bloques_terna_floor' (H : Finset (Finset V)) (k : ℕ) (unif : IsUniform H k)
    (pb : PorBloques b H) (p7 : P7 H) :
    3 * tau H ≤ Fintype.card V + 2 * Fintype.card J ∨ 4 * tau H ≤ 3 * k + Fintype.card J + 4 := by
  have h := teorema_bloques_terna_floor b H k unif pb p7
  have s : 3 * ∑ j, ((bloque b j).card + 2) / 3 ≤ Fintype.card V + 2 * Fintype.card J := by
    rw [Finset.mul_sum, card_bloques b]
    calc ∑ j, 3 * (((bloque b j).card + 2) / 3) ≤ ∑ j, ((bloque b j).card + 2) :=
          Finset.sum_le_sum fun j _ => by omega
      _ = ∑ j, (bloque b j).card + 2 * Fintype.card J := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rcases le_max_iff.mp h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

#print axioms terna_vacia_floor
#print axioms teorema_bloques_terna_floor
#print axioms teorema_bloques_terna_floor'

end Erdos644
