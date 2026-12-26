import Erdos644.ParejaTestigo

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos644

/-- Las siete rectas del plano de Fano: `{l, l+1, l+3}` en `ℤ/7`. -/
def fl (l : Fin 7) : Finset (Fin 7) := {l, l + 1, l + 3}

theorem fl_inter : ∀ l m : Fin 7, (fl l ∩ fl m).Nonempty := by unfold fl; decide

theorem fl_cuatro : ∀ i : Fin 7, i ∈ fl 0 →
    4 ≤ (Finset.univ.filter (fun l : Fin 6 => i ∉ fl l.succ)).card := by unfold fl; decide

theorem fl_tres : ∀ i : Fin 7, i ∉ fl 0 →
    (Finset.univ.filter (fun l : Fin 6 => i ∈ fl l.succ)).card ≤ 3 := by unfold fl; decide

section Bloques

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] (b : V → J)

def bloque (j : J) : Finset V := Finset.univ.filter (fun v => b v = j)

def perfil (F : Finset V) (j : J) : ℕ := (F.filter (fun v => b v = j)).card

/-- `H` es por bloques: la pertenencia solo depende del perfil. -/
def PorBloques (H : Finset (Finset V)) : Prop :=
  ∀ E ∈ H, ∀ F : Finset V, (∀ j, perfil b F j = perfil b E j) → F ∈ H

theorem mem_bloque (j : J) (v : V) : v ∈ bloque b j ↔ b v = j := by simp [bloque]

theorem perfil_eq (A : Finset V) (j : J) : perfil b A j = (bloque b j ∩ A).card := by
  unfold perfil; congr 1; ext v; simp [bloque, and_comm]

theorem card_perfil (F : Finset V) : F.card = ∑ j, perfil b F j :=
  Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (b x))

theorem card_bloques : Fintype.card V = ∑ j, (bloque b j).card := by
  have := card_perfil b (Finset.univ : Finset V)
  rw [Finset.card_univ] at this
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [perfil_eq]; simp

theorem union_bloques (G : J → Finset V) (hG : ∀ j, ∀ v ∈ G j, b v = j) (j : J) :
    perfil b (Finset.univ.biUnion G) j = (G j).card := by
  unfold perfil; congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j', hv⟩, bj⟩; rw [hG j' v hv] at bj; exact bj ▸ hv
  · intro hv; exact ⟨⟨j, hv⟩, hG j v hv⟩

/-- Elegir un subconjunto de `A` con perfil prescrito (menor o igual que el de `A`). -/
theorem elige_perfil (A : Finset V) (t : J → ℕ) (h : ∀ j, t j ≤ perfil b A j) :
    ∃ F ⊆ A, ∀ j, perfil b F j = t j := by
  have : ∀ j, ∃ G ⊆ A.filter (fun v => b v = j), G.card = t j := fun j =>
    Finset.exists_subset_card_eq (by simpa [perfil] using h j)
  choose G GA Gc using this
  have hG : ∀ j, ∀ v ∈ G j, b v = j := fun j v hv => (Finset.mem_filter.mp (GA j hv)).2
  refine ⟨Finset.univ.biUnion G, fun v hv => ?_, fun j => by rw [union_bloques b G hG, Gc]⟩
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
  exact (Finset.mem_filter.mp (GA j hj)).1

/-- Borrar `d_j` puntos de cada bloque. -/
theorem borrar (d : J → ℕ) (hd : ∀ j, d j ≤ (bloque b j).card) :
    ∃ Z : Finset V, Z.card = ∑ j, d j ∧ ∀ j, perfil b Z j = d j := by
  obtain ⟨Z, _, hZ⟩ := elige_perfil b Finset.univ d (fun j => by rw [perfil_eq]; simpa using hd j)
  exact ⟨Z, by rw [card_perfil b Z]; exact Finset.sum_congr rfl fun j _ => hZ j, hZ⟩

/-- Un `E` disjunto de `Z` tiene perfil `≤ c_j − |Z ∩ V_j|`. -/
theorem perfil_le_resto (E Z : Finset V) (dis : Disjoint E Z) (j : J) :
    perfil b E j + perfil b Z j ≤ (bloque b j).card := by
  rw [perfil_eq, perfil_eq, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  · exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right dis)

/-- `6a ≤ |S|` ⇒ seis clases disjuntas de tamaño `a` dentro de `S`. -/
theorem clases (S : Finset V) (a : ℕ) (h : 6 * a ≤ S.card) :
    ∃ D : Fin 6 → Finset V, (∀ l, D l ⊆ S) ∧ (∀ l, (D l).card = a) ∧
      ∀ l m, l ≠ m → Disjoint (D l) (D m) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 6 × Fin a) (β := S)
    (by simp; omega)
  have inj : ∀ l, Function.Injective (fun t : Fin a => ((e (l, t) : S) : V)) := fun l s t hst =>
    (Prod.mk.inj (e.injective (Subtype.ext hst))).2
  refine ⟨fun l => Finset.univ.image (fun t : Fin a => ((e (l, t) : S) : V)), ?_, ?_, ?_⟩
  · intro l v hv
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    exact (e (l, t)).2
  · intro l; rw [Finset.card_image_of_injective _ (inj l)]; simp
  · intro l m lm
    rw [Finset.disjoint_left]
    intro v hl hm
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hm
    exact lm (Prod.mk.inj (e.injective (Subtype.ext hs.symm))).1

/-- **Lema 4 + 3 de Fano.** -/
theorem cuatro_tres_nucleo (H : Finset (Finset V)) (pb : PorBloques b H) (Eq Ep : Finset V)
    (hq : Eq ∈ H) (hp : Ep ∈ H)
    (c1 : ∀ j, 6 * ((perfil b Eq j + 3) / 4) ≤ (bloque b j).card)
    (c2 : ∀ j, perfil b Ep j + 3 * ((perfil b Eq j + 3) / 4) ≤ (bloque b j).card) : ¬ P7 H := by
  intro p7
  obtain ⟨a, ha⟩ : ∃ a : J → ℕ, a = fun j => (perfil b Eq j + 3) / 4 := ⟨_, rfl⟩
  have ha' : ∀ j, a j = (perfil b Eq j + 3) / 4 := fun j => by rw [ha]
  have c1' : ∀ j, 6 * a j ≤ (bloque b j).card := fun j => by rw [ha' j]; exact c1 j
  choose D Dsub Dc Ddis using fun j => clases (bloque b j) (a j) (c1' j)
  have Db : ∀ j l v, v ∈ D j l → b v = j := fun j l v hv => (mem_bloque b j v).mp (Dsub j l hv)
  -- la recta de ausencias de cada punto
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
  obtain ⟨Av, hAv⟩ : ∃ Av : Fin 7 → Finset V, Av = fun i => Finset.univ.filter (fun v => i ∉ fl (L v)) :=
    ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin 7 → J → ℕ, t = fun i j => if i ∈ fl 0 then perfil b Eq j else perfil b Ep j :=
    ⟨_, rfl⟩
  have cont : ∀ i j, t i j ≤ perfil b (Av i) j := by
    intro i j
    rw [ht]; dsimp only
    by_cases hi : i ∈ fl 0
    · rw [if_pos hi]
      have sub : (Finset.univ.filter (fun l : Fin 6 => i ∉ fl l.succ)).biUnion (D j) ⊆
          (bloque b j ∩ Av i) := fun v hv => by
        obtain ⟨l, hl, hvl⟩ := Finset.mem_biUnion.mp hv
        have bv := Db j l v hvl
        refine Finset.mem_inter.mpr ⟨(mem_bloque b j v).mpr bv, ?_⟩
        rw [hAv]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hL1 l v (bv ▸ hvl)]
        exact (Finset.mem_filter.mp hl).2
      have cardU : ((Finset.univ.filter (fun l : Fin 6 => i ∉ fl l.succ)).biUnion (D j)).card =
          (Finset.univ.filter (fun l : Fin 6 => i ∉ fl l.succ)).card * a j := by
        rw [Finset.card_biUnion (fun l _ m _ lm => Ddis j l m lm)]
        simp [Dc]
      have := Finset.card_le_card sub
      have f4 := fl_cuatro i hi
      rw [perfil_eq b (Av i) j]
      have : 4 * a j ≤ (Finset.univ.filter (fun l : Fin 6 => i ∉ fl l.succ)).card * a j :=
        Nat.mul_le_mul_right _ f4
      have := ha' j
      omega
    · rw [if_neg hi]
      have sub : bloque b j \ Av i ⊆ (Finset.univ.filter (fun l : Fin 6 => i ∈ fl l.succ)).biUnion (D j) :=
        fun v hv => by
        obtain ⟨vb, vn⟩ := Finset.mem_sdiff.mp hv
        have bv := (mem_bloque b j v).mp vb
        have iL : i ∈ fl (L v) := by
          by_contra h
          exact vn (by rw [hAv]; simp [h])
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
      have f3 := fl_tres i hi
      have := Finset.card_le_card sub
      have := Finset.card_sdiff_add_card_inter (bloque b j) (Av i)
      have : (Finset.univ.filter (fun l : Fin 6 => i ∈ fl l.succ)).card * a j ≤ 3 * a j :=
        Nat.mul_le_mul_right _ f3
      rw [perfil_eq b (Av i) j]
      have := c2 j
      have := ha' j
      omega
  have ex : ∀ i, ∃ F ⊆ Av i, ∀ j, perfil b F j = t i j := fun i => elige_perfil b (Av i) (t i) (cont i)
  choose F FA Fp using ex
  have FH : ∀ i, F i ∈ H := fun i => by
    by_cases hi : i ∈ fl 0
    · exact pb Eq hq (F i) (fun j => by rw [Fp, ht]; simp [hi])
    · exact pb Ep hp (F i) (fun j => by rw [Fp, ht]; simp [hi])
  obtain ⟨x, y, c⟩ := dos_de H p7 F FH (by simp)
  obtain ⟨i, hi⟩ := fl_inter (L x) (L y)
  obtain ⟨ix, iy⟩ := Finset.mem_inter.mp hi
  rcases c i with h | h
  · have := FA i h
    rw [hAv] at this
    exact (Finset.mem_filter.mp this).2 ix
  · have := FA i h
    rw [hAv] at this
    exact (Finset.mem_filter.mp this).2 iy

/-- **Teorema A** (g-red T14): si hay `E_q ∈ H` con `6⌈q_j/4⌉ ≤ c_j` para todo `j` (`q` = su perfil) y `H`,
`k`-uniforme por bloques, cumple `P₇`, entonces `4τ ≤ 3k + 9M`. No interviene `n`. -/
theorem teorema_A (H : Finset (Finset V)) (k : ℕ) (unif : IsUniform H k) (pb : PorBloques b H)
    (p7 : P7 H) (Eq : Finset V) (hq : Eq ∈ H)
    (c1 : ∀ j, 6 * ((perfil b Eq j + 3) / 4) ≤ (bloque b j).card) :
    4 * tau H ≤ 3 * k + 9 * Fintype.card J := by
  by_contra h1
  push Not at h1
  obtain ⟨Z2, Z2c, Z2p⟩ := borrar b (fun j => 3 * ((perfil b Eq j + 3) / 4))
    (fun j => by have := c1 j; omega)
  have kq : ∑ j, perfil b Eq j = k := by rw [← card_perfil b Eq]; exact unif Eq hq
  have s2 : 4 * ∑ j, 3 * ((perfil b Eq j + 3) / 4) ≤ 3 * k + 9 * Fintype.card J := by
    rw [Finset.mul_sum]
    calc ∑ j, 4 * (3 * ((perfil b Eq j + 3) / 4)) ≤ ∑ j, (3 * perfil b Eq j + 9) :=
          Finset.sum_le_sum fun j _ => by omega
      _ = 3 * ∑ j, perfil b Eq j + 9 * Fintype.card J := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            smul_eq_mul, mul_comm (Fintype.card J) 9]
      _ = 3 * k + 9 * Fintype.card J := by rw [kq]
  have lt2 : Z2.card < tau H := by omega
  obtain ⟨Ep, EpH, dis2⟩ := exists_reply (H := H) lt2
  have c2 : ∀ j, perfil b Ep j + 3 * ((perfil b Eq j + 3) / 4) ≤ (bloque b j).card := fun j => by
    have := perfil_le_resto b Ep Z2 dis2 j
    have := Z2p j
    omega
  exact cuatro_tres_nucleo b H pb Eq Ep hq EpH c1 c2 p7


/-- **Teorema por bloques.** `H` `k`-uniforme por bloques con `P₇`: `τ ≤ máx(3k/4+9M/4, n/3+10M/3)`. -/
theorem teorema_bloques (H : Finset (Finset V)) (k : ℕ) (unif : IsUniform H k) (pb : PorBloques b H)
    (p7 : P7 H) : 4 * tau H ≤ 3 * k + 9 * Fintype.card J ∨ 3 * tau H ≤ Fintype.card V + 10 * Fintype.card J := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have sumM : ∀ f : J → ℕ, ∀ g : ℕ, (∀ j, f j ≤ g) → ∑ j, f j ≤ Fintype.card J * g := fun f g h => by
    calc ∑ j, f j ≤ ∑ _j : J, g := Finset.sum_le_sum fun j _ => h j
      _ = Fintype.card J * g := by simp
  have card_sum : ∀ f : J → ℕ, ∑ j : J, (f j + 10) = ∑ j, f j + 10 * Fintype.card J := fun f => by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  -- paso 1: borrar `c_j - 4⌊c_j/6⌋` puntos de cada bloque
  obtain ⟨Z, Zc, Zp⟩ := borrar b (fun j => (bloque b j).card - 4 * ((bloque b j).card / 6))
    (fun j => Nat.sub_le _ _)
  have s1 : 3 * ∑ j, ((bloque b j).card - 4 * ((bloque b j).card / 6)) ≤
      Fintype.card V + 10 * Fintype.card J := by
    rw [Finset.mul_sum, card_bloques b, ← card_sum]
    exact Finset.sum_le_sum fun j _ => by omega
  have lt1 : Z.card < tau H := by omega
  obtain ⟨Eq, EqH, dis1⟩ := exists_reply (H := H) lt1
  have qle : ∀ j, perfil b Eq j ≤ 4 * ((bloque b j).card / 6) := fun j => by
    have := perfil_le_resto b Eq Z dis1 j
    have := Zp j
    omega
  have c1 : ∀ j, 6 * ((perfil b Eq j + 3) / 4) ≤ (bloque b j).card := fun j => by
    have := qle j; omega
  have := teorema_A b H k unif pb p7 Eq EqH c1
  omega

/-- Con `4n ≤ 9k`: `τ ≤ 3k/4 + 10M/3`, o sea `12τ ≤ 9k + 40M`. -/
theorem teorema_bloques_9_4 (H : Finset (Finset V)) (k : ℕ) (unif : IsUniform H k) (pb : PorBloques b H)
    (p7 : P7 H) (n94 : 4 * Fintype.card V ≤ 9 * k) : 12 * tau H ≤ 9 * k + 40 * Fintype.card J := by
  rcases teorema_bloques b H k unif pb p7 with h | h <;> omega

end Bloques

/-- **No vacuidad (un solo bloque):** `K(7,4)` (`k = 4`, `c = 7`: `6·1 ≤ 7`, `4 + 3·1 ≤ 7`) no cumple `P₇`; el lema da
la séptupla de Fano. Con `J = Unit` y `b` constante. -/
theorem cuatro_tres_no_vacio : ¬ P7 ((Finset.univ : Finset (Fin 7)).powersetCard 4) := by
  have per : ∀ F : Finset (Fin 7), perfil (fun _ : Fin 7 => ()) F () = F.card := fun F => by
    simp [perfil]
  have cb : (bloque (fun _ : Fin 7 => ()) ()).card = 7 := by simp [bloque]
  have E4 : ({0, 1, 2, 3} : Finset (Fin 7)) ∈ (Finset.univ : Finset (Fin 7)).powersetCard 4 := by decide
  refine cuatro_tres_nucleo (fun _ : Fin 7 => ()) _ ?_ {0, 1, 2, 3} {0, 1, 2, 3} E4 E4 ?_ ?_
  · intro E hE F hF
    have h1 := hF ()
    rw [per, per] at h1
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h1.trans (Finset.mem_powersetCard.mp hE).2⟩
  · intro j; rw [per, cb]; decide
  · intro j; rw [per, cb]; decide

end Erdos644
