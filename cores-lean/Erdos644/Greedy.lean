/-
Erdős 644 · «Forbidding a set of low-degree points» (cores.tex, §2).

El manuscrito muestrea siete aristas al azar y usa la cota de la unión. Aquí se cuenta en su
lugar: de las `N⁷` 7-tuplas de aristas, cada una tiene (por `P₇`) un punto en al menos cuatro
posiciones, y las tuplas con un punto `v` fijo en cuatro posiciones fijas son `d_v⁴ N³`. Luego
`N⁷ ≤ 35 N³ ∑_v d_v⁴ ≤ 35 N³ (max d)³ k N`, es decir `N³ ≤ 35 k (max d)³` (`heavy_point`). Esta es
exactamente la desigualdad `1 ≤ 35 k (max_v p_v)³` del texto, con `p_v = d_v/N`.

El voraz (`greedy`, `greedy_log`) y la cota de prohibición (`forbidCost_of_degree`) siguen el
texto con `c = (35k)^{1/3}`: tras `⌈c log N⌉` pasos queda a lo sumo una arista, y basta un punto
más.
-/
import Erdos644.Anchored
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.unusedSectionVars false
set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Erdos644

open Finset

variable {V : Type*} [DecidableEq V]

/-- **Punto pesado.** En una familia no vacía con `P₇` y aristas de tamaño `≤ k` hay un punto
contenido en `d` aristas con `N³ ≤ 35 k d³`. -/
theorem heavy_point (F : Finset (Finset V)) (hF : F.Nonempty) (hP7 : P7 F) (k : ℕ)
    (hk : RankLE F k) :
    ∃ v, F.card ^ 3 ≤ 35 * k * (F.filter (fun E => v ∈ E)).card ^ 3 := by
  set N := F.card with hN
  set U : Finset V := F.biUnion id with hU
  have hNpos : 0 < N := card_pos.mpr hF
  -- (1) toda 7-tupla de aristas tiene un punto en al menos cuatro posiciones
  have hcover : Fintype.piFinset (fun _ : Fin 7 => F) ⊆
      U.biUnion (fun v => (univ.powersetCard 4 : Finset (Finset (Fin 7))).biUnion
        (fun S => Fintype.piFinset (fun i => if i ∈ S then F.filter (fun E => v ∈ E) else F))) := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    obtain ⟨X, hX2, hXtr⟩ := hP7 (univ.image f)
      (by intro E hE; obtain ⟨i, -, rfl⟩ := mem_image.mp hE; exact hf i)
      (card_image_le.trans (by simp))
    have hpos : ∀ i, ∃ x ∈ X, x ∈ f i := fun i => hXtr (f i) (mem_image_of_mem f (mem_univ i))
    obtain ⟨x, hxX, hx4⟩ : ∃ x ∈ X, 4 ≤ (univ.filter (fun i => x ∈ f i)).card := by
      by_contra hno
      push Not at hno
      have hsub : (univ : Finset (Fin 7)) ⊆ X.biUnion (fun x => univ.filter (fun i => x ∈ f i)) := by
        intro i _
        obtain ⟨x, hx, hxi⟩ := hpos i
        exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ i, hxi⟩⟩
      have h1 := (card_le_card hsub).trans card_biUnion_le
      have h3 : ∑ x ∈ X, (univ.filter (fun i => x ∈ f i)).card ≤ ∑ _x ∈ X, 3 :=
        sum_le_sum (fun x hx => by have := hno x hx; omega)
      simp only [card_univ, Fintype.card_fin] at h1
      simp only [sum_const, smul_eq_mul] at h3
      omega
    obtain ⟨S, hS, hS4⟩ := exists_subset_card_eq hx4
    obtain ⟨i0, hi0⟩ : S.Nonempty := card_pos.mp (by omega)
    have hxU : x ∈ U := mem_biUnion.mpr ⟨f i0, hf i0, (mem_filter.mp (hS hi0)).2⟩
    refine mem_biUnion.mpr ⟨x, hxU, mem_biUnion.mpr
      ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS4⟩, ?_⟩⟩
    rw [Fintype.mem_piFinset]
    intro i
    split_ifs with hi
    · exact mem_filter.mpr ⟨hf i, (mem_filter.mp (hS hi)).2⟩
    · exact hf i
  -- (2) las tuplas con `v` en cuatro posiciones fijas son `d_v⁴ N³`
  have hpiece : ∀ v, ∀ S ∈ (univ.powersetCard 4 : Finset (Finset (Fin 7))),
      (Fintype.piFinset (fun i => if i ∈ S then F.filter (fun E => v ∈ E) else F)).card =
        (F.filter (fun E => v ∈ E)).card ^ 4 * N ^ 3 := by
    intro v S hS
    rw [mem_powersetCard] at hS
    have hc : (univ.filter (fun i : Fin 7 => i ∉ S)).card = 3 := by
      rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
        card_univ, Fintype.card_fin, hS.2]
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card]
    rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, hS.2, hc]
  -- (3) N⁷ ≤ 35 N³ ∑_v d_v⁴
  have hcard := card_le_card hcover
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin] at hcard
  have hb : (U.biUnion (fun v => (univ.powersetCard 4 : Finset (Finset (Fin 7))).biUnion
        (fun S => Fintype.piFinset (fun i => if i ∈ S then F.filter (fun E => v ∈ E) else F)))).card
      ≤ ∑ v ∈ U, 35 * ((F.filter (fun E => v ∈ E)).card ^ 4 * N ^ 3) := by
    refine card_biUnion_le.trans (sum_le_sum fun v _ => ?_)
    refine card_biUnion_le.trans (le_of_eq ?_)
    rw [sum_congr rfl (hpiece v), sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      smul_eq_mul]
    rfl
  -- (4) grado máximo
  obtain ⟨E0, hE0⟩ := hF
  obtain ⟨X0, -, hX0⟩ := hP7 {E0} (by simpa using hE0) (by simp)
  obtain ⟨x0, -, hx0⟩ := hX0 E0 (mem_singleton_self E0)
  have hUne : U.Nonempty := ⟨x0, mem_biUnion.mpr ⟨E0, hE0, hx0⟩⟩
  obtain ⟨vm, -, hmax⟩ := exists_max_image U (fun v => (F.filter (fun E => v ∈ E)).card) hUne
  set dm := (F.filter (fun E => vm ∈ E)).card with hdm
  -- (5) ∑_v d_v = ∑_E |E| ≤ N k
  have hdeg : ∑ v ∈ U, (F.filter (fun E => v ∈ E)).card ≤ N * k := by
    rw [← double_count (fun E : Finset V => E) F U]
    calc ∑ E ∈ F, (E ∩ U).card ≤ ∑ _E ∈ F, k :=
          sum_le_sum (fun E hE => (card_le_card inter_subset_left).trans (hk E hE))
      _ = N * k := by rw [sum_const, smul_eq_mul]
  have h4 : ∑ v ∈ U, 35 * ((F.filter (fun E => v ∈ E)).card ^ 4 * N ^ 3) ≤
      ∑ v ∈ U, 35 * N ^ 3 * dm ^ 3 * (F.filter (fun E => v ∈ E)).card := by
    refine sum_le_sum fun v hv => ?_
    have hv' := hmax v hv
    have : (F.filter (fun E => v ∈ E)).card ^ 3 ≤ dm ^ 3 := Nat.pow_le_pow_left hv' 3
    calc 35 * ((F.filter (fun E => v ∈ E)).card ^ 4 * N ^ 3)
        = 35 * N ^ 3 * (F.filter (fun E => v ∈ E)).card ^ 3 * (F.filter (fun E => v ∈ E)).card := by
          ring
      _ ≤ 35 * N ^ 3 * dm ^ 3 * (F.filter (fun E => v ∈ E)).card := by gcongr
  have h4' : ∑ v ∈ U, 35 * N ^ 3 * dm ^ 3 * (F.filter (fun E => v ∈ E)).card =
      35 * N ^ 3 * dm ^ 3 * ∑ v ∈ U, (F.filter (fun E => v ∈ E)).card := by
    rw [mul_sum]
  have h5 : 35 * N ^ 3 * dm ^ 3 * ∑ v ∈ U, (F.filter (fun E => v ∈ E)).card ≤
      35 * N ^ 3 * dm ^ 3 * (N * k) := Nat.mul_le_mul_left _ hdeg
  have htot : N ^ 3 * N ^ 4 ≤ N ^ 4 * (35 * k * dm ^ 3) := by
    calc N ^ 3 * N ^ 4 = N ^ 7 := by ring
      _ ≤ 35 * N ^ 3 * dm ^ 3 * (N * k) := hcard.trans (hb.trans (h4.trans (h4'.le.trans h5)))
      _ = N ^ 4 * (35 * k * dm ^ 3) := by ring
  rw [mul_comm (N ^ 3)] at htot
  exact ⟨vm, Nat.le_of_mul_le_mul_left htot (pow_pos hNpos 4)⟩

/-- **Voraz.** Con `c ≥ 1`, `c³ = 35k`: si `|F| (1 − 1/c)^j ≤ 1`, la subfamilia `F ⊆ H` tiene una
transversal de a lo sumo `j + 1` puntos. -/
theorem greedy (H : Finset (Finset V)) (hP7 : P7 H) (hE : ∀ E ∈ H, E.Nonempty) (k : ℕ)
    (hk : RankLE H k) (c : ℝ) (hc1 : 1 ≤ c) (hc3 : c ^ 3 = 35 * k) :
    ∀ j : ℕ, ∀ F ⊆ H, (F.card : ℝ) * (1 - 1 / c) ^ j ≤ 1 →
      ∃ Y : Finset V, Y.card ≤ j + 1 ∧ IsTransversal F Y := by
  have h0 : (0 : ℝ) ≤ 1 - 1 / c := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hc1
  have hkpos : (0 : ℝ) < 35 * k := by rw [← hc3]; positivity
  intro j
  induction j with
  | zero =>
    intro F hF hN
    simp only [pow_zero, mul_one] at hN
    have hN' : F.card ≤ 1 := by exact_mod_cast hN
    rcases F.eq_empty_or_nonempty with rfl | ⟨E, hEF⟩
    · exact ⟨∅, by simp, fun E hE => absurd hE (notMem_empty E)⟩
    · obtain ⟨x, hx⟩ := hE E (hF hEF)
      refine ⟨{x}, by simp, fun E' hE' => ⟨x, mem_singleton_self x, ?_⟩⟩
      rw [card_le_one.mp hN' E' hE' E hEF]
      exact hx
  | succ j ih =>
    intro F hF hN
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, fun E hE => absurd hE (notMem_empty E)⟩
    obtain ⟨v, hv⟩ := heavy_point F hne (P7_mono hP7 hF) k (fun E hE => hk E (hF hE))
    set F' := F.filter (fun E => v ∉ E) with hF'
    have hcardF := card_filter_add_card_filter_not (s := F) (fun E => v ∈ E)
    have hd : (F.card : ℝ) / c ≤ (F.filter (fun E => v ∈ E)).card := by
      have h3 : ((F.card : ℝ) / c) ^ 3 ≤ ((F.filter (fun E => v ∈ E)).card : ℝ) ^ 3 := by
        rw [div_pow, hc3, div_le_iff₀ hkpos]
        have : ((F.card ^ 3 : ℕ) : ℝ) ≤ ((35 * k * (F.filter (fun E => v ∈ E)).card ^ 3 : ℕ) : ℝ) := by
          exact_mod_cast hv
        push_cast at this
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3
    have hF'le : (F'.card : ℝ) ≤ F.card * (1 - 1 / c) := by
      have : ((F.filter (fun E => v ∈ E)).card : ℝ) + F'.card = F.card := by exact_mod_cast hcardF
      have : (F.card : ℝ) / c = F.card * (1 / c) := by ring
      nlinarith
    obtain ⟨Y, hY, hYtr⟩ := ih F' ((filter_subset _ _).trans hF) (by
      calc (F'.card : ℝ) * (1 - 1 / c) ^ j ≤ F.card * (1 - 1 / c) * (1 - 1 / c) ^ j :=
            mul_le_mul_of_nonneg_right hF'le (pow_nonneg h0 j)
        _ = F.card * (1 - 1 / c) ^ (j + 1) := by ring
        _ ≤ 1 := hN)
    refine ⟨insert v Y, (card_insert_le _ _).trans (by omega), fun E hE => ?_⟩
    by_cases hvE : v ∈ E
    · exact ⟨v, mem_insert_self _ _, hvE⟩
    · obtain ⟨y, hy, hyE⟩ := hYtr E (mem_filter.mpr ⟨hE, hvE⟩)
      exact ⟨y, mem_insert_of_mem hy, hyE⟩

/-- **Cota logarítmica.** Una subfamilia `F ⊆ H` con `|F| ≤ M` (`M ≥ 1`) tiene una transversal
de a lo sumo `⌈c log M⌉ + 1` puntos. -/
theorem greedy_log (H : Finset (Finset V)) (hP7 : P7 H) (hE : ∀ E ∈ H, E.Nonempty) (k : ℕ)
    (hk : RankLE H k) (c : ℝ) (hc1 : 1 ≤ c) (hc3 : c ^ 3 = 35 * k) (F : Finset (Finset V))
    (hF : F ⊆ H) (M : ℕ) (hM : 1 ≤ M) (hFM : F.card ≤ M) :
    ∃ Y : Finset V, Y.card ≤ ⌈c * Real.log M⌉₊ + 1 ∧ IsTransversal F Y := by
  apply greedy H hP7 hE k hk c hc1 hc3 _ F hF
  set j := ⌈c * Real.log M⌉₊ with hj
  have hcpos : (0 : ℝ) < c := by linarith
  have h0 : (0 : ℝ) ≤ 1 - 1 / c := by
    rw [sub_nonneg, div_le_one hcpos]; exact hc1
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hexp : 1 - 1 / c ≤ Real.exp (-(1 / c)) := by
    have := Real.add_one_le_exp (-(1 / c)); linarith
  have hpow : (1 - 1 / c) ^ j ≤ Real.exp (-(1 / c)) ^ j := pow_le_pow_left₀ h0 hexp j
  rw [← Real.exp_nat_mul] at hpow
  have hjc : Real.log M ≤ j / c := by
    rw [le_div_iff₀ hcpos]
    have := Nat.le_ceil (c * Real.log M)
    linarith
  have hle : Real.exp (j * (-(1 / c))) ≤ Real.exp (-Real.log M) := by
    apply Real.exp_le_exp.mpr
    have : (j : ℝ) * (-(1 / c)) = -(j / c) := by ring
    linarith
  rw [Real.exp_neg, Real.exp_log hMpos] at hle
  have hFM' : (F.card : ℝ) ≤ M := by exact_mod_cast hFM
  calc (F.card : ℝ) * (1 - 1 / c) ^ j ≤ M * (M : ℝ)⁻¹ :=
        mul_le_mul hFM' (hpow.trans hle) (pow_nonneg h0 _) hMpos.le
    _ = 1 := mul_inv_cancel₀ hMpos.ne'

/-- El parámetro `s` de cores.tex: `0` si `Z = ∅`, y `⌈(35k)^{1/3} log(kD)⌉ + 1` en otro caso
(logaritmo natural). -/
noncomputable def sParam (k D : ℕ) (Z : Finset V) : ℕ :=
  if Z = ∅ then 0 else ⌈(35 * (k : ℝ)) ^ ((1 : ℝ) / 3) * Real.log ((k : ℝ) * D)⌉₊ + 1

/-- **Prohibir puntos de grado bajo cuesta a lo sumo `s`.** Si cada punto de `Z` está en a lo
sumo `D` aristas, `D ≥ 1` y `k ≥ 1`, entonces `ForbidCost H Z k s` con `s = sParam k D Z`. -/
theorem forbidCost_of_degree (H : Finset (Finset V)) (hP7 : P7 H) (hE : ∀ E ∈ H, E.Nonempty)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : RankLE H k) (Z : Finset V) (D : ℕ) (hD : 1 ≤ D)
    (hdeg : ∀ z ∈ Z, (H.filter (fun E => z ∈ E)).card ≤ D) :
    ForbidCost H Z k (sParam k D Z) := by
  intro W hWZ hWk
  by_cases hZ : Z = ∅
  · subst hZ
    have hW : W = ∅ := subset_empty.mp hWZ
    subst hW
    refine ⟨∅, by simp, fun E _ hEW => ?_⟩
    obtain ⟨x, hx, -⟩ := hEW
    exact absurd hx (notMem_empty x)
  set c : ℝ := (35 * (k : ℝ)) ^ ((1 : ℝ) / 3) with hc
  have h35 : (0 : ℝ) ≤ 35 * (k : ℝ) := by positivity
  have hc3 : c ^ 3 = 35 * k := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul h35]
    norm_num
  have hc1 : 1 ≤ c := by
    by_contra hlt
    push Not at hlt
    have hc0 : 0 ≤ c := by positivity
    have : c ^ 3 < 1 := pow_lt_one₀ hc0 hlt (by norm_num)
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  -- la subfamilia de las aristas que cortan a W tiene a lo sumo kD miembros
  set F := H.filter (fun E => ∃ x ∈ W, x ∈ E) with hF
  have hFM : F.card ≤ k * D := by
    have hsub : F ⊆ W.biUnion (fun w => H.filter (fun E => w ∈ E)) := by
      intro E hE
      obtain ⟨hEH, x, hxW, hxE⟩ := mem_filter.mp hE
      exact mem_biUnion.mpr ⟨x, hxW, mem_filter.mpr ⟨hEH, hxE⟩⟩
    calc F.card ≤ ∑ w ∈ W, (H.filter (fun E => w ∈ E)).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _w ∈ W, D := sum_le_sum (fun w hw => hdeg w (hWZ hw))
      _ = W.card * D := by rw [sum_const, smul_eq_mul]
      _ ≤ k * D := Nat.mul_le_mul_right D hWk
  obtain ⟨Y, hY, hYtr⟩ := greedy_log H hP7 hE k hk c hc1 hc3 F (filter_subset _ _) (k * D)
    (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) hFM
  refine ⟨Y, ?_, fun E hE hEW => hYtr E (mem_filter.mpr ⟨hE, hEW⟩)⟩
  rw [sParam, if_neg hZ]
  push_cast at hY
  exact hY

end Erdos644
