import Erdos644.CuatroTres

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos644

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] (b : V → J)

/-- `H` es `q`-saturada: todo `A` con al menos `q_j` puntos en cada bloque contiene una arista. -/
def Saturada (H : Finset (Finset V)) (q : J → ℕ) : Prop :=
  ∀ A : Finset V, (∀ j, q j ≤ perfil b A j) → ∃ E ∈ H, E ⊆ A

/-- **4 + 3 por saturación**, para `H` cualquiera. -/
theorem cuatro_tres_saturado (H : Finset (Finset V)) (q : J → ℕ) (sat : Saturada b H q)
    (c1 : ∀ j, 6 * ((q j + 3) / 4) ≤ (bloque b j).card)
    (t : 3 * ∑ j, (q j + 3) / 4 < tau H) : ¬ P7 H := by
  intro p7
  obtain ⟨a, ha⟩ : ∃ a : J → ℕ, a = fun j => (q j + 3) / 4 := ⟨_, rfl⟩
  have ha' : ∀ j, a j = (q j + 3) / 4 := fun j => by rw [ha]
  have c1' : ∀ j, 6 * a j ≤ (bloque b j).card := fun j => by rw [ha' j]; exact c1 j
  choose D Dsub Dc Ddis using fun j => clases (bloque b j) (a j) (c1' j)
  have Db : ∀ j l v, v ∈ D j l → b v = j := fun j l v hv => (mem_bloque b j v).mp (Dsub j l hv)
  obtain ⟨L, hL⟩ : ∃ L : V → Fin 7, L = fun v =>
      if h : ∃ l, v ∈ D (b v) l then (Classical.choose h).succ else 0 := ⟨_, rfl⟩
  have hL1 : ∀ l v, v ∈ D (b v) l → L v = l.succ := fun l v hv => by
    have h : ∃ l, v ∈ D (b v) l := ⟨l, hv⟩
    rw [hL]; simp only [dif_pos h]
    congr 1
    by_contra ne
    exact Finset.disjoint_left.mp (Ddis (b v) _ _ ne) (Classical.choose_spec h) hv
  have hL2 : ∀ l v, L v = l.succ → v ∈ D (b v) l := fun l v hv => by
    by_cases h : ∃ l, v ∈ D (b v) l
    · rw [hL] at hv; simp only [dif_pos h] at hv
      have e : Classical.choose h = l := Fin.succ_injective _ hv
      have := Classical.choose_spec h
      rwa [e] at this
    · rw [hL] at hv; simp only [dif_neg h] at hv
      exact absurd hv (Fin.succ_ne_zero l).symm
  have ex : ∀ i : Fin 7, ∃ F ∈ H, ∀ v ∈ F, i ∉ fl (L v) := by
    intro i
    by_cases hi : i ∈ fl 0
    · have cont : ∀ j, q j ≤ perfil b (Finset.univ.filter (fun v => i ∉ fl (L v))) j := by
        intro j
        have sub : (Finset.univ.filter (fun l : Fin 6 => i ∉ fl l.succ)).biUnion (D j) ⊆
            (bloque b j ∩ Finset.univ.filter (fun v => i ∉ fl (L v))) := fun v hv => by
          obtain ⟨l, hl, hvl⟩ := Finset.mem_biUnion.mp hv
          have bv := Db j l v hvl
          refine Finset.mem_inter.mpr ⟨(mem_bloque b j v).mpr bv, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hL1 l v (bv ▸ hvl)]
          exact (Finset.mem_filter.mp hl).2
        have cardU : ((Finset.univ.filter (fun l : Fin 6 => i ∉ fl l.succ)).biUnion (D j)).card =
            (Finset.univ.filter (fun l : Fin 6 => i ∉ fl l.succ)).card * a j := by
          rw [Finset.card_biUnion (fun l _ m _ lm => Ddis j l m lm)]
          simp [Dc]
        have := Finset.card_le_card sub
        rw [perfil_eq b (Finset.univ.filter (fun v => i ∉ fl (L v))) j]
        have : 4 * a j ≤ (Finset.univ.filter (fun l : Fin 6 => i ∉ fl l.succ)).card * a j :=
          Nat.mul_le_mul_right _ (fl_cuatro i hi)
        have := ha' j
        omega
      obtain ⟨E, EH, sub⟩ := sat _ cont
      exact ⟨E, EH, fun v hv => (Finset.mem_filter.mp (sub hv)).2⟩
    · obtain ⟨Di, hDi⟩ : ∃ Di : Finset V, Di = Finset.univ.filter (fun v => i ∈ fl (L v)) := ⟨_, rfl⟩
      have per : ∀ j, perfil b Di j ≤ 3 * a j := by
        intro j
        have sub : bloque b j ∩ Di ⊆
            (Finset.univ.filter (fun l : Fin 6 => i ∈ fl l.succ)).biUnion (D j) := fun v hv => by
          obtain ⟨vb, vD⟩ := Finset.mem_inter.mp hv
          have bv := (mem_bloque b j v).mp vb
          have iL : i ∈ fl (L v) := by rw [hDi] at vD; exact (Finset.mem_filter.mp vD).2
          have L0 : L v ≠ 0 := fun h => hi (h ▸ iL)
          obtain ⟨l, hl⟩ : ∃ l : Fin 6, L v = l.succ := by
            revert L0
            refine Fin.cases (fun h => absurd rfl h) (fun l _ => ⟨l, rfl⟩) (L v)
          refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl ▸ iL⟩, ?_⟩
          have := hL2 l v hl
          rwa [bv] at this
        have cardU : ((Finset.univ.filter (fun l : Fin 6 => i ∈ fl l.succ)).biUnion (D j)).card ≤
            (Finset.univ.filter (fun l : Fin 6 => i ∈ fl l.succ)).card * a j := by
          refine Finset.card_biUnion_le.trans ?_
          simp [Dc]
        have : (Finset.univ.filter (fun l : Fin 6 => i ∈ fl l.succ)).card * a j ≤ 3 * a j :=
          Nat.mul_le_mul_right _ (fl_tres i hi)
        have := Finset.card_le_card sub
        rw [perfil_eq b Di j]
        omega
      have small : Di.card < tau H := by
        have s := Finset.sum_le_sum (s := Finset.univ) (fun j _ => per j)
        rw [← card_perfil b Di, ← Finset.mul_sum] at s
        have e : ∑ j, a j = ∑ j, (q j + 3) / 4 := by rw [ha]
        omega
      obtain ⟨E, EH, dis⟩ := exists_reply (H := H) small
      refine ⟨E, EH, fun v hv iL => ?_⟩
      refine Finset.disjoint_left.mp dis hv ?_
      rw [hDi]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, iL⟩
  choose F FH Fa using ex
  obtain ⟨x, y, c⟩ := dos_de H p7 F FH (by simp)
  obtain ⟨i, hi⟩ := fl_inter (L x) (L y)
  obtain ⟨ix, iy⟩ := Finset.mem_inter.mp hi
  rcases c i with h | h
  · exact Fa i x h ix
  · exact Fa i y h iy

/-- Una familia por bloques con una arista de perfil `q` es `q`-saturada (así `teorema_A` es un caso). -/
theorem saturada_de_bloques (H : Finset (Finset V)) (pb : PorBloques b H) (E : Finset V) (hE : E ∈ H) :
    Saturada b H (perfil b E) := fun A h => by
  obtain ⟨F, FA, Fp⟩ := elige_perfil b A (perfil b E) h
  exact ⟨F, pb E hE F Fp, FA⟩

set_option maxHeartbeats 1000000 in
/-- **Lema 37.1 (terna vacía).** `3` aristas sin punto común y `4` respuestas. `(|U| + 3)/2 = ⌈|U|/2⌉ + 1`. -/
theorem terna_vacia (H : Finset (Finset V)) (p7 : P7 H) (A B C : Finset V) (hA : A ∈ H) (hB : B ∈ H)
    (hC : C ∈ H) (vac : A ∩ B ∩ C = ∅) : tau H ≤ ((A ∪ B ∪ C).card + 3) / 2 := by
  by_contra big
  have nt : ∀ v, v ∈ A → v ∈ B → v ∈ C → False := fun v a b' c => by
    have : v ∈ A ∩ B ∩ C := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨a, b'⟩, c⟩
    rw [vac] at this
    exact Finset.notMem_empty _ this
  -- mitades de `A∖C`, `C∖B`, `B∖A`
  have half : ∀ S : Finset V, ∃ P Q : Finset V, P ∪ Q = S ∧ P.card = (S.card + 1) / 2
      ∧ Q.card ≤ (S.card + 1) / 2 := fun S => by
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
  have three : ∀ X Y Z : Finset V, ∀ x y z : ℕ, X.card ≤ (x + 1) / 2 → Y.card ≤ (y + 1) / 2 →
      Z.card ≤ (z + 1) / 2 → x + y + z ≤ (A ∪ B ∪ C).card → (X ∪ Y ∪ Z).card < tau H := by
    intro X Y Z x y z hx hy hz s
    have := Finset.card_union_le (X ∪ Y) Z
    have := Finset.card_union_le X Y
    omega
  obtain ⟨F2, F2H, d2⟩ := exists_reply (H := H) (three P1 P2 Q3 _ _ _ p1.le p2.le q3 parts)
  obtain ⟨F4, F4H, d4⟩ := exists_reply (H := H) (three Q1 P2 P3 _ _ _ q1 p2.le p3.le parts)
  obtain ⟨F5, F5H, d5⟩ := exists_reply (H := H) (three P1 Q2 P3 _ _ _ p1.le q2 p3.le parts)
  obtain ⟨F6, F6H, d6⟩ := exists_reply (H := H) (three Q1 Q2 Q3 _ _ _ q1 q2 q3 parts)
  -- recta de ausencias de cada punto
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

/-- En un bloque con `⌈3q/2⌉` puntos caben tres `q`-conjuntos sin punto común, de unión `≤ ⌈3q/2⌉`. -/
theorem tres_copias (S : Finset V) (q : ℕ) (h : (3 * q + 1) / 2 ≤ S.card) :
    ∃ A B C : Finset V, A ⊆ S ∧ B ⊆ S ∧ C ⊆ S ∧ A.card = q ∧ B.card = q ∧ C.card = q
      ∧ A ∩ B ∩ C = ∅ ∧ (A ∪ B ∪ C).card ≤ (3 * q + 1) / 2 := by
  obtain ⟨X, XS, Xc⟩ := Finset.exists_subset_card_eq (s := S) (n := q / 2 + q % 2) (by omega)
  obtain ⟨Y, YS, Yc⟩ := Finset.exists_subset_card_eq (s := S \ X) (n := q / 2)
    (by rw [Finset.card_sdiff_of_subset XS]; omega)
  have XY : Disjoint X Y := Finset.disjoint_left.mpr fun v hx hy => (Finset.mem_sdiff.mp (YS hy)).2 hx
  have XYS : X ∪ Y ⊆ S := Finset.union_subset XS (YS.trans Finset.sdiff_subset)
  have cXY : (X ∪ Y).card = q / 2 + q % 2 + q / 2 := by rw [Finset.card_union_of_disjoint XY, Xc, Yc]
  obtain ⟨Z, ZS, Zc⟩ := Finset.exists_subset_card_eq (s := S \ (X ∪ Y)) (n := q / 2)
    (by rw [Finset.card_sdiff_of_subset XYS]; omega)
  have XZ : Disjoint X Z := Finset.disjoint_left.mpr fun v hx hz =>
    (Finset.mem_sdiff.mp (ZS hz)).2 (Finset.mem_union_left _ hx)
  have YZ : Disjoint Y Z := Finset.disjoint_left.mpr fun v hy hz =>
    (Finset.mem_sdiff.mp (ZS hz)).2 (Finset.mem_union_right _ hy)
  have XYZS : X ∪ Y ∪ Z ⊆ S := Finset.union_subset XYS (ZS.trans Finset.sdiff_subset)
  have cXYZ : (X ∪ Y ∪ Z).card = q / 2 + q % 2 + q / 2 + q / 2 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨XZ, YZ⟩), cXY, Zc]
  obtain ⟨W, WS, Wc⟩ := Finset.exists_subset_card_eq (s := S \ (X ∪ Y ∪ Z)) (n := q % 2)
    (by rw [Finset.card_sdiff_of_subset XYZS]; omega)
  have nW : ∀ v ∈ W, v ∉ X ∧ v ∉ Y ∧ v ∉ Z := fun v hv => by
    have := (Finset.mem_sdiff.mp (WS hv)).2
    simp only [Finset.mem_union, not_or] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have YZW : Disjoint (Y ∪ Z) W := Finset.disjoint_left.mpr fun v h hw => by
    rcases Finset.mem_union.mp h with h | h
    exacts [(nW v hw).2.1 h, (nW v hw).2.2 h]
  have WsS : W ⊆ S := WS.trans Finset.sdiff_subset
  have YsS : Y ⊆ S := YS.trans Finset.sdiff_subset
  have ZsS : Z ⊆ S := ZS.trans Finset.sdiff_subset
  refine ⟨X ∪ Y, X ∪ Z, Y ∪ Z ∪ W, XYS, Finset.union_subset XS ZsS,
    Finset.union_subset (Finset.union_subset YsS ZsS) WsS, by omega,
    by rw [Finset.card_union_of_disjoint XZ, Xc, Zc]; omega,
    by rw [Finset.card_union_of_disjoint YZW, Finset.card_union_of_disjoint YZ, Yc, Zc, Wc]; omega,
    ?_, ?_⟩
  · refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
    obtain ⟨hab, hc⟩ := Finset.mem_inter.mp hv
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hab
    have vX : v ∈ X := by
      rcases Finset.mem_union.mp ha with h | h
      · exact h
      rcases Finset.mem_union.mp hb with h' | h'
      · exact h'
      exact absurd h' (Finset.disjoint_left.mp YZ h)
    rcases Finset.mem_union.mp hc with h | h
    · rcases Finset.mem_union.mp h with h | h
      exacts [Finset.disjoint_left.mp XY vX h, Finset.disjoint_left.mp XZ vX h]
    · exact (nW v h).1 vX
  · have sub : (X ∪ Y) ∪ (X ∪ Z) ∪ (Y ∪ Z ∪ W) ⊆ X ∪ Y ∪ Z ∪ W := fun v hv => by
      simp only [Finset.mem_union] at hv ⊢
      tauto
    have := Finset.card_le_card sub
    have := Finset.card_union_le (X ∪ Y ∪ Z) W
    omega

/-- **Teorema 37.3.** `H` `k`-uniforme por bloques con `P₇`: `τ ≤ máx(∑⌈c_j/3⌉, ⌈(3k+M)/4⌉ + 1)`. -/
theorem teorema_bloques_terna (H : Finset (Finset V)) (k : ℕ) (unif : IsUniform H k) (pb : PorBloques b H)
    (p7 : P7 H) : tau H ≤ max (∑ j, ((bloque b j).card + 2) / 3)
      ((3 * k + Fintype.card J + 3) / 4 + 1) := by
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
  have T := terna_vacia H p7 _ _ _ (mem A As Ac) (mem B Bs Bc) (mem C Cs Cc) empty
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

/-- Forma del informe: `3τ ≤ n + 2M` o `4τ ≤ 3k + M + 8`. -/
theorem teorema_bloques_terna' (H : Finset (Finset V)) (k : ℕ) (unif : IsUniform H k)
    (pb : PorBloques b H) (p7 : P7 H) :
    3 * tau H ≤ Fintype.card V + 2 * Fintype.card J ∨ 4 * tau H ≤ 3 * k + Fintype.card J + 8 := by
  have h := teorema_bloques_terna b H k unif pb p7
  have s : 3 * ∑ j, ((bloque b j).card + 2) / 3 ≤ Fintype.card V + 2 * Fintype.card J := by
    rw [Finset.mul_sum, card_bloques b]
    calc ∑ j, 3 * (((bloque b j).card + 2) / 3) ≤ ∑ j, ((bloque b j).card + 2) :=
          Finset.sum_le_sum fun j _ => by omega
      _ = ∑ j, (bloque b j).card + 2 * Fintype.card J := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rcases le_max_iff.mp h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- **No vacuidad de la saturación:** `K(7,4)` es `4`-saturada con un bloque, `3·1 < τ`; luego no cumple `P₇`. -/
theorem cuatro_tres_saturado_no_vacio : ¬ P7 ((Finset.univ : Finset (Fin 7)).powersetCard 4) := by
  have per : ∀ F : Finset (Fin 7), perfil (fun _ : Fin 7 => ()) F () = F.card := fun F => by
    simp [perfil]
  have cb : (bloque (fun _ : Fin 7 => ()) ()).card = 7 := by simp [bloque]
  refine cuatro_tres_saturado (fun _ : Fin 7 => ()) _ (fun _ => 4) (fun A h => ?_) (fun j => ?_) ?_
  · have := h ()
    rw [per] at this
    obtain ⟨E, EA, Ec⟩ := Finset.exists_subset_card_eq this
    exact ⟨E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Ec⟩, EA⟩
  · rw [cb]; decide
  · have t : 4 ≤ tau ((Finset.univ : Finset (Fin 7)).powersetCard 4) := by
      refine le_csInf ⟨_, Finset.univ, fun E hE => ?_, rfl⟩ ?_
      · obtain ⟨x, hx⟩ : E.Nonempty := Finset.card_pos.mp (by
          rw [(Finset.mem_powersetCard.mp hE).2]; decide)
        exact ⟨x, Finset.mem_univ _, hx⟩
      · rintro n ⟨X, hX, rfl⟩
        by_contra c
        obtain ⟨E, EX, Ec⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ X) (n := 4) (by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          omega)
        obtain ⟨x, xX, xE⟩ := hX E (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Ec⟩)
        exact (Finset.mem_sdiff.mp (EX xE)).2 xX
    have e : ∑ _j : Unit, (4 + 3) / 4 = 1 := by simp
    omega

end Erdos644
