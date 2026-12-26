/-
Erdős 644 · Proposición `equality` de cores.tex (§5, prueba en §7): la familia completa
`binom([7m+2], 4m+1)`.

Aquí se formaliza todo salvo `P₇`: `t = n − k + 1 = 3m + 2`, `τ* = n/k` (el peso uniforme
`1/k` es un cubrimiento y todo cubrimiento pesa al menos `n/k`, por doble conteo), y la
igualdad en (F) y en la primera rama de (F⁺). La propiedad `P₇` de la familia está en
`IgualdadP7.lean`.
-/
import Erdos644.Fraccional

set_option linter.unusedSectionVars false
set_option linter.style.header false
set_option linter.unusedDecidableInType false

namespace Erdos644

open Finset

/-- La familia completa `binom([n], k)` sobre `Fin n`. -/
def complete (n k : ℕ) : Finset (Finset (Fin n)) := powersetCard k univ

theorem complete_nonempty_edges (n k : ℕ) (hk : 1 ≤ k) :
    ∀ E ∈ complete n k, E.Nonempty := by
  intro E hE
  rw [complete, mem_powersetCard] at hE
  exact card_pos.mp (by omega)

/-- `τ(binom([n], k)) = n − k + 1` para `1 ≤ k ≤ n`. -/
theorem tau_complete (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    tau (complete n k) = n - k + 1 := by
  apply le_antisymm
  · obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (n := n - k + 1) (by simp; omega)
    calc tau (complete n k) ≤ X.card := tau_le_card (by
          intro E hE
          rw [complete, mem_powersetCard] at hE
          by_contra h
          push Not at h
          have hd : Disjoint E X := disjoint_left.mpr (fun x hxE hxX => h x hxX hxE)
          have h1 := card_union_of_disjoint hd
          have h2 := card_le_univ (E ∪ X)
          simp only [Fintype.card_fin] at h2
          omega)
      _ = n - k + 1 := hX
  · have hmem : tau (complete n k) ∈
        {m : ℕ | ∃ X : Finset (Fin n), IsTransversal (complete n k) X ∧ X.card = m} :=
      Nat.sInf_mem ⟨_, _, isTransversal_univ (complete_nonempty_edges n k hk), rfl⟩
    obtain ⟨X, hX, hc⟩ := hmem
    rw [← hc]
    by_contra hlt
    push Not at hlt
    obtain ⟨E, hE, hEc⟩ := exists_subset_card_eq (s := Xᶜ) (n := k)
      (by rw [card_compl, Fintype.card_fin]; omega)
    obtain ⟨x, hxX, hxE⟩ := hX E (by rw [complete, mem_powersetCard]; exact ⟨subset_univ _, hEc⟩)
    exact (mem_compl.mp (hE hxE)) hxX

/-- Número de aristas de `binom([n], k+1)` que contienen un punto dado: `C(n−1, k)`. -/
theorem card_complete_mem (n k : ℕ) (v : Fin n) :
    ((complete n (k + 1)).filter (fun E => v ∈ E)).card = (n - 1).choose k := by
  have heq : (complete n (k + 1)).filter (fun E => v ∈ E) =
      (powersetCard k (univ.erase v)).image (insert v) := by
    ext E
    simp only [complete, mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨hc, hv⟩
      refine ⟨E.erase v, ⟨?_, ?_⟩, insert_erase hv⟩
      · intro x hx
        simp only [mem_erase] at hx ⊢
        exact ⟨hx.1, mem_univ x⟩
      · rw [card_erase_of_mem hv, hc]; rfl
    · rintro ⟨F, ⟨hF, hFc⟩, rfl⟩
      have hvF : v ∉ F := fun h => by simpa using hF h
      exact ⟨by rw [card_insert_of_notMem hvF, hFc], mem_insert_self v F⟩
  rw [heq, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ v), card_univ,
    Fintype.card_fin]
  intro F hF G hG hFG
  simp only [mem_coe, mem_powersetCard] at hF hG
  have hvF : v ∉ F := fun h => by simpa using hF.1 h
  have hvG : v ∉ G := fun h => by simpa using hG.1 h
  have := congrArg (fun S => S.erase v) hFG
  simp only [erase_insert hvF, erase_insert hvG] at this
  exact this

/-- El peso uniforme `1/k` es un cubrimiento fraccionario de `binom([n], k)`, de peso `n/k`. -/
theorem complete_uniform_cover {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n k : ℕ) (hk : 1 ≤ k) :
    IsFracCover (complete n k) (fun _ => (1 : K) / k) ∧
      ∑ _v : Fin n, (1 : K) / k = n / k := by
  have hkK : (k : K) ≠ 0 := by positivity
  refine ⟨⟨fun _ => by positivity, fun F hF => ?_⟩, ?_⟩
  · rw [complete, mem_powersetCard] at hF
    rw [sum_const, hF.2, nsmul_eq_mul]
    field_simp
    rfl
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- Todo cubrimiento fraccionario de `binom([n], k)` pesa al menos `n/k` (doble conteo:
la «matriz fraccionaria uniforme» sobre todas las aristas). -/
theorem complete_cover_ge {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (w : Fin n → K)
    (hw : IsFracCover (complete n k) w) :
    (n : K) / k ≤ ∑ v, w v := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set c := n'.choose k' with hc
  have hcount : ∀ v : Fin (n' + 1),
      ((complete (n' + 1) (k' + 1)).filter (fun E => v ∈ E)).card = c := by
    intro v; rw [card_complete_mem]; rfl
  -- doble conteo
  have hdc : ∑ E ∈ complete (n' + 1) (k' + 1), ∑ v ∈ E, w v = ∑ v, w v * c := by
    calc ∑ E ∈ complete (n' + 1) (k' + 1), ∑ v ∈ E, w v
        = ∑ E ∈ complete (n' + 1) (k' + 1), ∑ v, (if v ∈ E then w v else 0) := by
          refine sum_congr rfl (fun E _ => ?_)
          rw [sum_ite_mem, univ_inter]
      _ = ∑ v, ∑ E ∈ complete (n' + 1) (k' + 1), (if v ∈ E then w v else 0) := sum_comm
      _ = ∑ v, w v * c := by
          refine sum_congr rfl (fun v _ => ?_)
          rw [← sum_filter, sum_const, hcount v, nsmul_eq_mul, mul_comm]
  have hge : ((complete (n' + 1) (k' + 1)).card : K) ≤
      ∑ E ∈ complete (n' + 1) (k' + 1), ∑ v ∈ E, w v := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    exact sum_le_sum (fun E hE => by simpa using hw.2 E hE)
  rw [hdc, ← sum_mul] at hge
  have hcardH : (complete (n' + 1) (k' + 1)).card = (n' + 1).choose (k' + 1) := by
    rw [complete, card_powersetCard, card_univ, Fintype.card_fin]
  rw [hcardH] at hge
  have hid : (n' + 1) * c = (n' + 1).choose (k' + 1) * (k' + 1) := Nat.add_one_mul_choose_eq n' k'
  have hidK : ((n' + 1 : ℕ) : K) * c = ((n' + 1).choose (k' + 1) : K) * (k' + 1 : ℕ) := by
    exact_mod_cast hid
  have hcpos : (0 : K) < c := by
    have : 0 < c := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hkpos : (0 : K) < ((k' + 1 : ℕ) : K) := by positivity
  rw [div_le_iff₀ hkpos]
  -- de z·c ≥ C(n,k) y n·c = C(n,k)·k se sigue n ≤ z·k
  have : ((n' + 1 : ℕ) : K) * c ≤ (∑ v, w v) * ((k' + 1 : ℕ) : K) * c := by
    rw [hidK]
    have := mul_le_mul_of_nonneg_right hge hkpos.le
    nlinarith
  exact le_of_mul_le_mul_right this hcpos

/-- **Proposición `equality`, salvo `P₇`.** Para `m ≥ 1`, la familia `binom([7m+2], 4m+1)`
tiene `t = 3m + 2` y `τ* = (7m+2)/(4m+1)` (alcanzado por el peso uniforme, cota inferior
para todo cubrimiento), y en `z = τ*` hay igualdad en (F) y en la primera rama de (F⁺),
que es aplicable porque `τ* ≤ 2`. -/
theorem equality_family (m : ℕ) (hm : 1 ≤ m) :
    tau (complete (7 * m + 2) (4 * m + 1)) = 3 * m + 2 ∧
    (∀ w : Fin (7 * m + 2) → ℚ, IsFracCover (complete (7 * m + 2) (4 * m + 1)) w →
      ((7 * m + 2 : ℕ) : ℚ) / ((4 * m + 1 : ℕ) : ℚ) ≤ ∑ v, w v) ∧
    IsFracCover (complete (7 * m + 2) (4 * m + 1)) (fun _ => (1 : ℚ) / ((4 * m + 1 : ℕ) : ℚ)) ∧
    ∑ _v : Fin (7 * m + 2), (1 : ℚ) / ((4 * m + 1 : ℕ) : ℚ) =
      ((7 * m + 2 : ℕ) : ℚ) / ((4 * m + 1 : ℕ) : ℚ) ∧
    ((7 * m + 2 : ℕ) : ℚ) / ((4 * m + 1 : ℕ) : ℚ) ≤ 2 ∧
    ((3 * m + 2 : ℕ) : ℚ) = ((4 * m + 1 : ℕ) : ℚ) *
      (4 * (((7 * m + 2 : ℕ) : ℚ) / ((4 * m + 1 : ℕ) : ℚ)) - 1) / 8 + 9 / 8 ∧
    ((3 * m + 2 : ℕ) : ℚ) = ((6 * ((4 * m + 1 : ℕ) : ℚ) + 5) *
      (((7 * m + 2 : ℕ) : ℚ) / ((4 * m + 1 : ℕ) : ℚ) - 1) + 3) /
      (4 * (((7 * m + 2 : ℕ) : ℚ) / ((4 * m + 1 : ℕ) : ℚ)) - 1) := by
  have hk : (0 : ℚ) < ((4 * m + 1 : ℕ) : ℚ) := by positivity
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  refine ⟨?_, fun w hw => complete_cover_ge _ _ (by omega) (by omega) w hw,
    (complete_uniform_cover _ _ (by omega)).1, (complete_uniform_cover _ _ (by omega)).2,
    ?_, ?_, ?_⟩
  · rw [tau_complete _ _ (by omega) (by omega)]; omega
  · rw [div_le_iff₀ hk]; push_cast; linarith
  · push_cast; field_simp; ring
  · have h24 : (0 : ℚ) < 24 * m + 7 := by positivity
    push_cast
    have hne : (4 : ℚ) * ((7 * m + 2) / (4 * m + 1)) - 1 ≠ 0 := by
      rw [show (4 : ℚ) * ((7 * m + 2) / (4 * m + 1)) - 1 = (24 * m + 7) / (4 * m + 1) by
        field_simp; ring]
      positivity
    rw [eq_div_iff hne]
    field_simp
    ring

end Erdos644
