import Erdos644.Defs

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

/-- Bajo `P₇`, una familia indexada no vacía de `≤ 7` aristas tiene un transversal `{x, y}`. -/
lemma dos_de {α : Type*} [Fintype α] [Nonempty α] (H : Finset (Finset V)) (p7 : P7 H)
    (f : α → Finset V) (fH : ∀ a, f a ∈ H) (c : Fintype.card α ≤ 7) :
    ∃ x y : V, ∀ a, x ∈ f a ∨ y ∈ f a := by
  obtain ⟨X, X2, hX⟩ := p7 (Finset.univ.image f)
    (fun E hE => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hE
      exact fH a)
    (Finset.card_image_le.trans (by simpa using c))
  have tr : ∀ a, ∃ z ∈ X, z ∈ f a := fun a =>
    hX (f a) (Finset.mem_image_of_mem f (Finset.mem_univ a))
  obtain ⟨a0⟩ : Nonempty α := inferInstance
  obtain ⟨z0, z0X, _⟩ := tr a0
  have : ∃ x y, X ⊆ {x, y} := by
    have h1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨z0, z0X⟩
    rcases Nat.lt_or_ge X.card 2 with h | h
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show X.card = 1 by omega)
      exact ⟨x, x, by rw [hx]; simp⟩
    · obtain ⟨x, y, _, hx⟩ := Finset.card_eq_two.mp (show X.card = 2 by omega)
      exact ⟨x, y, by rw [hx]⟩
  obtain ⟨x, y, sub⟩ := this
  refine ⟨x, y, fun a => ?_⟩
  obtain ⟨z, zX, zf⟩ := tr a
  rcases Finset.mem_insert.mp (sub zX) with h | h
  · exact Or.inl (h ▸ zf)
  · exact Or.inr ((Finset.mem_singleton.mp h) ▸ zf)

/-! ### Lema 4 + 3 -/

theorem cuatro_tres (H : Finset (Finset V)) (p7 : P7 H) (F : Fin 4 → Finset V) (FH : ∀ i, F i ∈ H)
    (P : Finset V) (pares : ∀ x y : V, (∀ i, x ∈ F i ∨ y ∈ F i) → x ∈ P ∧ y ∈ P) :
    tau H ≤ (2 * P.card + 2) / 3 := by
  by_contra big
  -- tres trozos de al menos `⌊|P|/3⌋` puntos que cubren `P`
  obtain ⟨Q0, s0, c0⟩ := Finset.exists_subset_card_eq (s := P) (n := P.card / 3) (by omega)
  have h0 := Finset.card_sdiff_add_card_eq_card s0
  obtain ⟨Q1, s1, c1⟩ := Finset.exists_subset_card_eq (s := P \ Q0) (n := P.card / 3) (by omega)
  have h1 := Finset.card_sdiff_add_card_eq_card s1
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 3 → Finset V, Q = ![Q0, Q1, (P \ Q0) \ Q1] := ⟨_, rfl⟩
  have e0 : Q 0 = Q0 := by rw [hQ]; rfl
  have e1 : Q 1 = Q1 := by rw [hQ]; rfl
  have e2 : Q 2 = (P \ Q0) \ Q1 := by rw [hQ]; rfl
  have tres : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := by decide
  have Qs : ∀ l, Q l ⊆ P := fun l => by
    rcases tres l with rfl | rfl | rfl
    · rw [e0]; exact s0
    · rw [e1]; exact s1.trans Finset.sdiff_subset
    · rw [e2]; exact Finset.sdiff_subset.trans Finset.sdiff_subset
  have Qc : ∀ l, P.card / 3 ≤ (Q l).card := fun l => by
    rcases tres l with rfl | rfl | rfl
    · rw [e0]; exact c0.ge
    · rw [e1]; exact c1.ge
    · rw [e2]; omega
  have cubre : ∀ x ∈ P, ∃ l, x ∈ Q l := fun x hx => by
    by_cases a : x ∈ Q0
    · exact ⟨0, by rw [e0]; exact a⟩
    by_cases b : x ∈ Q1
    · exact ⟨1, by rw [e1]; exact b⟩
    exact ⟨2, by
      rw [e2]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, a⟩, b⟩⟩
  have d01 : ∀ z ∈ Q 0, z ∉ Q 1 := fun z h0 h1 => by
    rw [e0] at h0; rw [e1] at h1
    exact (Finset.mem_sdiff.mp (s1 h1)).2 h0
  have d02 : ∀ z ∈ Q 0, z ∉ Q 2 := fun z h0 h => by
    rw [e0] at h0; rw [e2] at h
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 h0
  have d12 : ∀ z ∈ Q 1, z ∉ Q 2 := fun z h1 h => by
    rw [e1] at h1; rw [e2] at h
    exact (Finset.mem_sdiff.mp h).2 h1
  have disj : ∀ a b : Fin 3, a ≠ b → ∀ z ∈ Q a, z ∉ Q b := by
    intro a b ab z za zb
    rcases tres a with rfl | rfl | rfl <;> rcases tres b with rfl | rfl | rfl
    exacts [ab rfl, d01 z za zb, d02 z za zb, d01 z zb za, ab rfl, d12 z za zb, d02 z zb za,
      d12 z zb za, ab rfl]
  have resp : ∀ l, ∃ G ∈ H, Disjoint G (P \ Q l) := fun l => by
    have h := Finset.card_sdiff_add_card_eq_card (Qs l)
    have := Qc l
    exact exists_reply (H := H) (S := P \ Q l) (by omega)
  choose G GH Gd using resp
  obtain ⟨x, y, c⟩ := dos_de H p7 (Sum.elim F G) (fun a => by rcases a with i | l; exacts [FH i, GH l])
    (by simp)
  obtain ⟨xP, yP⟩ := pares x y (fun i => c (Sum.inl i))
  obtain ⟨i, hi⟩ := cubre x xP
  obtain ⟨j, hj⟩ := cubre y yP
  have otro : ∀ i j : Fin 3, ∃ l, l ≠ i ∧ l ≠ j := by decide
  obtain ⟨l, li, lj⟩ := otro i j
  -- `x` e `y` quedan fuera de `G l`
  have fuera : ∀ z ∈ P, ∀ m, z ∈ Q m → m ≠ l → z ∉ G l := fun z zP m zm ml zG =>
    Finset.disjoint_left.mp (Gd l) zG (Finset.mem_sdiff.mpr ⟨zP, disj m l ml z zm⟩)
  rcases c (Sum.inr l) with h | h
  · exact fuera x xP i hi li.symm h
  · exact fuera y yP j hj lj.symm h

/-- La forma de la fuente: cuatro aristas sin punto común, `P` = puntos de los pares que las cortan
(y entonces `P` está en la unión de las cuatro). -/
theorem cuatro_tres_fuente [Fintype V] (H : Finset (Finset V)) (p7 : P7 H) (F : Fin 4 → Finset V)
    (FH : ∀ i, F i ∈ H) (sin : ∀ x, ∃ i, x ∉ F i) (P : Finset V)
    (hP : P = Finset.univ.filter (fun x => ∃ y, ∀ i, x ∈ F i ∨ y ∈ F i)) :
    tau H ≤ (2 * P.card + 2) / 3 ∧ P ⊆ Finset.univ.biUnion F := by
  refine ⟨cuatro_tres H p7 F FH P (fun x y c => ?_), fun x hx => ?_⟩
  · rw [hP]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, c⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, fun i => (c i).symm⟩⟩
  · rw [hP] at hx
    obtain ⟨y, c⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨i, hi⟩ := sin y
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (c i).resolve_right hi⟩

/-! ### Lema N y Lema PD -/

theorem lema_N : ∀ r, 1 ≤ r → ∀ (𝒯 : Finset (Finset V)) (W : Finset V), (∀ T ∈ 𝒯, T ⊆ W) →
    (∀ f : Fin r → Finset V, (∀ i, f i ∈ 𝒯) → ∃ x, ∀ i, x ∈ f i) →
    ∃ S ⊆ W, S.card ≤ W.card / r + 1 ∧ IsTransversal 𝒯 S := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro 𝒯 W sub inter
    refine ⟨W, subset_rfl, by rw [Nat.div_one]; omega, fun T hT => ?_⟩
    obtain ⟨x, hx⟩ := inter (fun _ => T) (fun _ => hT)
    exact ⟨x, sub T hT (hx 0), hx 0⟩
  | succ r hr ih =>
    intro 𝒯 W sub inter
    rcases 𝒯.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, Finset.empty_subset _, by simp, fun T hT => by simp at hT⟩
    obtain ⟨T0, h0, min⟩ := Finset.exists_min_image 𝒯 Finset.card ne
    have m1 : 1 ≤ T0.card := by
      obtain ⟨x, hx⟩ := inter (fun _ => T0) (fun _ => h0)
      exact Finset.card_pos.mpr ⟨x, hx 0⟩
    have mW := Finset.card_le_card (sub T0 h0)
    by_cases small : T0.card * (r + 1) ≤ r * W.card
    · -- trazas sobre `T0`
      obtain ⟨S, SW, Sc, tr⟩ := ih (𝒯.image (fun T => T ∩ T0)) T0
        (fun T hT => by
          obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT
          exact Finset.inter_subset_right)
        (fun f hf => by
          have h : ∀ i, ∃ U ∈ 𝒯, U ∩ T0 = f i := fun i => Finset.mem_image.mp (hf i)
          choose g g𝒯 ge using h
          obtain ⟨x, hx⟩ := inter (Fin.cons T0 g) (Fin.cases h0 g𝒯)
          refine ⟨x, fun i => ?_⟩
          rw [← ge i]
          exact Finset.mem_inter.mpr ⟨by simpa using hx i.succ, by simpa using hx 0⟩)
      refine ⟨S, SW.trans (sub T0 h0), Sc.trans (Nat.add_le_add_right ?_ 1), fun T hT => ?_⟩
      · rw [Nat.le_div_iff_mul_le (by omega)]
        have h1 := Nat.div_mul_le_self T0.card r
        refine Nat.le_of_mul_le_mul_left (c := r) ?_ (by omega)
        calc r * (T0.card / r * (r + 1)) = (T0.card / r * r) * (r + 1) := by ring
          _ ≤ T0.card * (r + 1) := Nat.mul_le_mul_right _ h1
          _ ≤ r * W.card := small
      · obtain ⟨x, xS, xT⟩ := tr (T ∩ T0) (Finset.mem_image_of_mem _ hT)
        exact ⟨x, xS, (Finset.mem_inter.mp xT).1⟩
    · -- todos los miembros son grandes
      obtain ⟨S, SW, Sc⟩ := Finset.exists_subset_card_eq (s := W) (n := W.card - T0.card + 1)
        (by omega)
      have le : W.card - T0.card ≤ W.card / (r + 1) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have h4 : r * W.card < T0.card * (r + 1) := not_le.mp small
        have e : (W.card - T0.card) * (r + 1) + T0.card * (r + 1) = r * W.card + W.card := by
          rw [← Nat.add_mul, Nat.sub_add_cancel mW]; ring
        omega
      refine ⟨S, SW, by omega, fun T hT => ?_⟩
      by_contra no
      have dis : Disjoint S T := Finset.disjoint_left.mpr fun x xS xT => no ⟨x, xS, xT⟩
      have := Finset.card_le_card (Finset.union_subset SW (sub T hT))
      rw [Finset.card_union_of_disjoint dis] at this
      have := min T hT
      omega

/-- El paso común de PD: si las respuestas que evitan `R` se cortan `r` a `r` en `K_B`, sale la cota. -/
lemma PD_paso (H : Finset (Finset V)) (R KB : Finset V) (r : ℕ) (r1 : 1 ≤ r)
    (inter : ∀ f : Fin r → Finset V, (∀ i, f i ∈ H ∧ Disjoint (f i) R) → ∃ x ∈ KB, ∀ i, x ∈ f i) :
    tau H ≤ R.card + KB.card / r + 1 := by
  obtain ⟨S, SW, Sc, tr⟩ := lema_N r r1 ((H.filter (fun F => Disjoint F R)).image (fun F => F ∩ KB))
    KB (fun T hT => by
      obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hT
      exact Finset.inter_subset_right)
    (fun f hf => by
      have h : ∀ i, ∃ F ∈ H.filter (fun F => Disjoint F R), F ∩ KB = f i := fun i =>
        Finset.mem_image.mp (hf i)
      choose g gm ge using h
      obtain ⟨x, xK, hx⟩ := inter g (fun i => Finset.mem_filter.mp (gm i))
      exact ⟨x, fun i => by rw [← ge i]; exact Finset.mem_inter.mpr ⟨hx i, xK⟩⟩)
  have T : IsTransversal H (R ∪ S) := fun F hF => by
    by_cases d : Disjoint F R
    · obtain ⟨x, xS, xF⟩ := tr (F ∩ KB) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hF, d⟩))
      exact ⟨x, Finset.mem_union_right _ xS, (Finset.mem_inter.mp xF).1⟩
    · obtain ⟨x, xF, xR⟩ := Finset.not_disjoint_iff.mp d
      exact ⟨x, Finset.mem_union_left _ xR, xF⟩
  have := (tau_le_card T).trans (Finset.card_union_le R S)
  omega

variable [Fintype V]

/-- Los puntos comunes a todas las `B i`. -/
def nucleoB {j : ℕ} (B : Fin j → Finset V) : Finset V := Finset.univ.filter (fun x => ∀ i, x ∈ B i)

/-- **Lema PD.** -/
theorem PD (H : Finset (Finset V)) (p7 : P7 H) (E0 E1 : Finset V) (h0 : E0 ∈ H) (h1 : E1 ∈ H)
    (j : ℕ) (j1 : 1 ≤ j) (j4 : j ≤ 4) (B : Fin j → Finset V) (BH : ∀ i, B i ∈ H)
    (B0 : ∀ i, Disjoint (B i) E0) (B1 : ∀ i, Disjoint (B i) E1) :
    tau H ≤ (E0 ∩ E1).card + (nucleoB B).card / (5 - j) + 1 := by
  refine PD_paso H (E0 ∩ E1) (nucleoB B) (5 - j) (by omega) (fun f hf => ?_)
  obtain ⟨x, y, c⟩ := dos_de H p7 (α := Fin 2 ⊕ Fin j ⊕ Fin (5 - j))
    (Sum.elim ![E0, E1] (Sum.elim B f))
    (fun a => by
      rcases a with i | i | i
      · revert i; exact Fin.forall_fin_two.mpr ⟨h0, h1⟩
      · exact BH i
      · exact (hf i).1)
    (by simp; omega)
  have c0 : x ∈ E0 ∨ y ∈ E0 := c (Sum.inl 0)
  have c1 : x ∈ E1 ∨ y ∈ E1 := c (Sum.inl 1)
  have cB : ∀ i, x ∈ B i ∨ y ∈ B i := fun i => c (Sum.inr (Sum.inl i))
  have cF : ∀ i, x ∈ f i ∨ y ∈ f i := fun i => c (Sum.inr (Sum.inr i))
  have nB0 : ∀ i z, z ∈ B i → z ∉ E0 := fun i z h => Finset.disjoint_left.mp (B0 i) h
  have nB1 : ∀ i z, z ∈ B i → z ∉ E1 := fun i z h => Finset.disjoint_left.mp (B1 i) h
  have nf : ∀ i z, z ∈ E0 ∩ E1 → z ∉ f i := fun i z h hf' =>
    Finset.disjoint_left.mp (hf i).2 hf' h
  -- Lema 24.1: salvo el orden, `u ∈ K_A` y `v ∈ K_B`
  have forzado : ∀ u v : V, u ∈ E0 → (u ∈ E1 ∨ v ∈ E1) → (∀ i, u ∈ B i ∨ v ∈ B i) →
      (∀ i, u ∈ f i ∨ v ∈ f i) → ∃ x ∈ nucleoB B, ∀ i, x ∈ f i := by
    intro u v u0 u1 uB uf
    have vB : ∀ i, v ∈ B i := fun i => (uB i).resolve_left fun h => nB0 i u h u0
    have uE1 : u ∈ E1 := u1.resolve_right (nB1 ⟨0, j1⟩ v (vB _))
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, vB⟩, fun i => ?_⟩
    exact (uf i).resolve_left (nf i u (Finset.mem_inter.mpr ⟨u0, uE1⟩))
  rcases c0 with u | u
  · exact forzado x y u c1 cB cF
  · exact forzado y x u c1.symm (fun i => (cB i).symm) (fun i => (cF i).symm)

/-- **2 + 1:** `τ ≤ |E₀ ∩ E₁| + ⌊k/4⌋ + 1`. -/
theorem PD_21 (H : Finset (Finset V)) (p7 : P7 H) (E0 E1 B : Finset V) (h0 : E0 ∈ H) (h1 : E1 ∈ H)
    (hB : B ∈ H) (d0 : Disjoint B E0) (d1 : Disjoint B E1) (k : ℕ) (Bk : B.card ≤ k) :
    tau H ≤ (E0 ∩ E1).card + k / 4 + 1 := by
  have h : tau H ≤ (E0 ∩ E1).card + (nucleoB (fun _ : Fin 1 => B)).card / 4 + 1 :=
    PD H p7 E0 E1 h0 h1 1 le_rfl (by omega) (fun _ => B) (fun _ => hB) (fun _ => d0) (fun _ => d1)
  have : (nucleoB (fun _ : Fin 1 => B)).card ≤ k := le_trans (Finset.card_le_card fun x hx =>
    (Finset.mem_filter.mp hx).2 0) Bk
  have := Nat.div_le_div_right (c := 4) this
  omega

/-- **2 + 2:** `τ ≤ |E₀ ∩ E₁| + ⌊|B₁ ∩ B₂|/3⌋ + 1`. -/
theorem PD_22 (H : Finset (Finset V)) (p7 : P7 H) (E0 E1 B1 B2 : Finset V) (h0 : E0 ∈ H)
    (h1 : E1 ∈ H) (hB1 : B1 ∈ H) (hB2 : B2 ∈ H) (d10 : Disjoint B1 E0) (d11 : Disjoint B1 E1)
    (d20 : Disjoint B2 E0) (d21 : Disjoint B2 E1) :
    tau H ≤ (E0 ∩ E1).card + (B1 ∩ B2).card / 3 + 1 := by
  have h : tau H ≤ (E0 ∩ E1).card + (nucleoB ![B1, B2]).card / 3 + 1 :=
    PD H p7 E0 E1 h0 h1 2 (by omega) (by omega) ![B1, B2]
      (Fin.forall_fin_two.mpr ⟨hB1, hB2⟩) (Fin.forall_fin_two.mpr ⟨d10, d20⟩)
      (Fin.forall_fin_two.mpr ⟨d11, d21⟩)
  have : (nucleoB ![B1, B2]).card ≤ (B1 ∩ B2).card := Finset.card_le_card fun x hx => by
    have h := (Finset.mem_filter.mp hx).2
    exact Finset.mem_inter.mpr ⟨h 0, h 1⟩
  have := Nat.div_le_div_right (c := 3) this
  omega

/-- **2 + 2 robusto:** ningún punto en tres de las cuatro; `M` = los puntos de las clases cruzadas. -/
theorem PD_22_robusto (H : Finset (Finset V)) (p7 : P7 H) (E0 E1 B1 B2 : Finset V) (h0 : E0 ∈ H)
    (h1 : E1 ∈ H) (hB1 : B1 ∈ H) (hB2 : B2 ∈ H)
    (t1 : ∀ x, x ∈ E0 → x ∈ E1 → x ∉ B1 ∧ x ∉ B2)
    (t2 : ∀ x, x ∈ B1 → x ∈ B2 → x ∉ E0 ∧ x ∉ E1) :
    tau H ≤ (E0 ∩ E1).card + ((E0 ∪ E1) ∩ (B1 ∪ B2)).card + (B1 ∩ B2).card / 3 + 1 := by
  have U := Finset.card_union_le (E0 ∩ E1) ((E0 ∪ E1) ∩ (B1 ∪ B2))
  refine le_trans (PD_paso H ((E0 ∩ E1) ∪ ((E0 ∪ E1) ∩ (B1 ∪ B2))) (B1 ∩ B2) 3 (by omega)
    (fun f hf => ?_)) (by omega)
  obtain ⟨x, y, c⟩ := dos_de H p7 (α := Fin 4 ⊕ Fin 3) (Sum.elim ![E0, E1, B1, B2] f)
    (fun a => by
      rcases a with i | i
      · fin_cases i; exacts [h0, h1, hB1, hB2]
      · exact (hf i).1)
    (by simp)
  have c0 : x ∈ E0 ∨ y ∈ E0 := c (Sum.inl 0)
  have c1 : x ∈ E1 ∨ y ∈ E1 := c (Sum.inl 1)
  have c2 : x ∈ B1 ∨ y ∈ B1 := c (Sum.inl 2)
  have c3 : x ∈ B2 ∨ y ∈ B2 := c (Sum.inl 3)
  have cF : ∀ i, x ∈ f i ∨ y ∈ f i := fun i => c (Sum.inr i)
  have nR : ∀ i z, z ∈ (E0 ∩ E1) ∪ ((E0 ∪ E1) ∩ (B1 ∪ B2)) → z ∉ f i := fun i z h hf' =>
    Finset.disjoint_left.mp (hf i).2 hf' h
  have cruz : ∀ z, (z ∈ E0 ∨ z ∈ E1) → (z ∈ B1 ∨ z ∈ B2) → ∀ i, z ∉ f i := fun z e b i =>
    nR i z (Finset.mem_union_right _ (Finset.mem_inter.mpr
      ⟨Finset.mem_union.mpr e, Finset.mem_union.mpr b⟩))
  -- o los dos puntos son cruzados, o uno está en `K_A` y el otro en `K_B`
  have caso : (((x ∈ E0 ∨ x ∈ E1) ∧ (x ∈ B1 ∨ x ∈ B2)) ∧
        ((y ∈ E0 ∨ y ∈ E1) ∧ (y ∈ B1 ∨ y ∈ B2))) ∨
      (x ∈ E0 ∩ E1 ∧ y ∈ B1 ∩ B2) ∨ (y ∈ E0 ∩ E1 ∧ x ∈ B1 ∩ B2) := by
    have tipo : ∀ u v : V, (u ∈ E0 ∨ v ∈ E0) → (u ∈ E1 ∨ v ∈ E1) → (u ∈ B1 ∨ v ∈ B1) →
        (u ∈ B2 ∨ v ∈ B2) → u ∈ E0 → u ∈ E1 →
        u ∈ E0 ∩ E1 ∧ v ∈ B1 ∩ B2 := fun u v _ _ h2 h3 a b => by
      obtain ⟨n1, n2⟩ := t1 u a b
      exact ⟨Finset.mem_inter.mpr ⟨a, b⟩,
        Finset.mem_inter.mpr ⟨h2.resolve_left n1, h3.resolve_left n2⟩⟩
    have tipoB : ∀ u v : V, (u ∈ E0 ∨ v ∈ E0) → (u ∈ E1 ∨ v ∈ E1) → u ∈ B1 → u ∈ B2 →
        v ∈ E0 ∩ E1 ∧ u ∈ B1 ∩ B2 := fun u v h0 h1 a b => by
      obtain ⟨n0, n1⟩ := t2 u a b
      exact ⟨Finset.mem_inter.mpr ⟨h0.resolve_left n0, h1.resolve_left n1⟩,
        Finset.mem_inter.mpr ⟨a, b⟩⟩
    by_cases xA : x ∈ E0 ∧ x ∈ E1
    · exact Or.inr (Or.inl (tipo x y c0 c1 c2 c3 xA.1 xA.2))
    by_cases yA : y ∈ E0 ∧ y ∈ E1
    · exact Or.inr (Or.inr (tipo y x c0.symm c1.symm c2.symm c3.symm yA.1 yA.2))
    by_cases xB : x ∈ B1 ∧ x ∈ B2
    · exact Or.inr (Or.inr (tipoB x y c0 c1 xB.1 xB.2))
    by_cases yB : y ∈ B1 ∧ y ∈ B2
    · exact Or.inr (Or.inl (tipoB y x c0.symm c1.symm yB.1 yB.2))
    -- cada punto está en a lo sumo una de cada pareja, y entre los dos cubren las cuatro
    have uno : ∀ u v : V, (u ∈ E0 ∨ v ∈ E0) → (u ∈ E1 ∨ v ∈ E1) → ¬ (v ∈ E0 ∧ v ∈ E1) →
        u ∈ E0 ∨ u ∈ E1 := fun u v h0 h1 n => by
      rcases h0 with h | h
      · exact Or.inl h
      rcases h1 with h' | h'
      · exact Or.inr h'
      exact (n ⟨h, h'⟩).elim
    have dos : ∀ u v : V, (u ∈ B1 ∨ v ∈ B1) → (u ∈ B2 ∨ v ∈ B2) → ¬ (v ∈ B1 ∧ v ∈ B2) →
        u ∈ B1 ∨ u ∈ B2 := fun u v h0 h1 n => by
      rcases h0 with h | h
      · exact Or.inl h
      rcases h1 with h' | h'
      · exact Or.inr h'
      exact (n ⟨h, h'⟩).elim
    exact Or.inl ⟨⟨uno x y c0 c1 yA, dos x y c2 c3 yB⟩,
      uno y x c0.symm c1.symm xA, dos y x c2.symm c3.symm xB⟩
  rcases caso with ⟨⟨xe, xb⟩, ye, yb⟩ | ⟨xA, yB⟩ | ⟨yA, xB⟩
  · exact ((cF 0).elim (cruz x xe xb 0) (cruz y ye yb 0)).elim
  · exact ⟨y, yB, fun i => (cF i).resolve_left (nR i x (Finset.mem_union_left _ xA))⟩
  · exact ⟨x, xB, fun i => (cF i).resolve_right (nR i y (Finset.mem_union_left _ yA))⟩

/-- **No vacuidad:** `E₀ = 01`, `E₁ = 02`, `B = 34`; PD 2 + 1 es justo (`τ = 2`). -/
theorem PD_no_vacio : ∃ (H : Finset (Finset (Fin 5))) (E0 E1 B : Finset (Fin 5)),
    P7 H ∧ E0 ∈ H ∧ E1 ∈ H ∧ B ∈ H ∧ Disjoint B E0 ∧ Disjoint B E1 ∧ 2 ≤ tau H ∧
    tau H ≤ (E0 ∩ E1).card + 2 / 4 + 1 := by
  obtain ⟨H, hH⟩ : ∃ H : Finset (Finset (Fin 5)), H = {{0, 1}, {0, 2}, {3, 4}} := ⟨_, rfl⟩
  have tr : IsTransversal H {0, 3} := by unfold IsTransversal; rw [hH]; decide
  have p7 : P7 H := fun S hS _ => ⟨{0, 3}, by decide, fun E hE => tr E (hS hE)⟩
  have m0 : ({0, 1} : Finset (Fin 5)) ∈ H := by rw [hH]; decide
  have m1 : ({0, 2} : Finset (Fin 5)) ∈ H := by rw [hH]; decide
  have mB : ({3, 4} : Finset (Fin 5)) ∈ H := by rw [hH]; decide
  have t2 : 2 ≤ tau H := by
    have no : ∀ z : Fin 5, ¬ ∀ E ∈ H, z ∈ E := by rw [hH]; decide +kernel
    unfold tau
    refine le_csInf ⟨_, {0, 3}, tr, rfl⟩ ?_
    rintro n ⟨Z, hZ, rfl⟩
    by_contra h
    obtain ⟨z, zZ, _⟩ := hZ _ mB
    refine no z (fun E hE => ?_)
    obtain ⟨w, wZ, wE⟩ := hZ E hE
    rwa [Finset.card_le_one.mp (by omega) w wZ z zZ] at wE
  exact ⟨H, {0, 1}, {0, 2}, {3, 4}, p7, m0, m1, mB, by decide, by decide, t2,
    PD_21 H p7 _ _ _ m0 m1 mB (by decide) (by decide) 2 (by decide)⟩

end Erdos644
