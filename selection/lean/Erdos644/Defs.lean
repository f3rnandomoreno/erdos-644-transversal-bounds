/-
Erdős 644 · definiciones (definiciones comunes).

* Una familia es `H : Finset (Finset V)` sobre un tipo finito de vértices `V`.
* `IsTransversal H X`: `X` corta a todas las aristas («A transversal meets every edge»).
* `P7 H`: toda subfamilia de a lo sumo siete aristas tiene una transversal de
  tamaño a lo sumo dos.
* `tau H`: tamaño mínimo de una transversal (ínfimo en ℕ; si no hay transversales vale 0,
  caso excluido por las hipótesis de los teoremas, que piden aristas no vacías).
* Cubrimiento fraccionario: `w : V → K` con `0 ≤ w v` y `1 ≤ ∑ v ∈ F, w v` para toda
  arista; su peso es `z = ∑ v, w v`. `K` es cualquier cuerpo ordenado (ℚ, ℝ, …).
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

set_option linter.unusedSectionVars false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

/-- `X` es una transversal de `H`: corta a todas las aristas. -/
def IsTransversal (H : Finset (Finset V)) (X : Finset V) : Prop :=
  ∀ E ∈ H, ∃ x ∈ X, x ∈ E

/-- Propiedad `P₇`: cada subfamilia de a lo sumo siete aristas tiene una transversal
de tamaño a lo sumo dos. -/
def P7 (H : Finset (Finset V)) : Prop :=
  ∀ S ⊆ H, S.card ≤ 7 → ∃ X : Finset V, X.card ≤ 2 ∧ IsTransversal S X

/-- Número de transversal `τ(H)`: mínimo tamaño de una transversal. -/
noncomputable def tau (H : Finset (Finset V)) : ℕ :=
  sInf {n : ℕ | ∃ X : Finset V, IsTransversal H X ∧ X.card = n}

/-- `H` tiene aristas de tamaño a lo sumo `k`. -/
def RankLE (H : Finset (Finset V)) (k : ℕ) : Prop := ∀ E ∈ H, E.card ≤ k

/-- `H` es `k`-uniforme. -/
def IsUniform (H : Finset (Finset V)) (k : ℕ) : Prop := ∀ E ∈ H, E.card = k

/-- `w` es un cubrimiento fraccionario de `H` (pesos no negativos, peso ≥ 1 en cada arista). -/
def IsFracCover {K : Type*} [Field K] [LinearOrder K] (H : Finset (Finset V))
    (w : V → K) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ F ∈ H, 1 ≤ ∑ v ∈ F, w v

/-! ### Hechos básicos sobre `tau` -/

theorem tau_le_card {H : Finset (Finset V)} {X : Finset V} (hX : IsTransversal H X) :
    tau H ≤ X.card :=
  Nat.sInf_le ⟨X, hX, rfl⟩

/-- Todo conjunto de tamaño menor que `τ` tiene una arista disjunta («reply»). -/
theorem exists_reply {H : Finset (Finset V)} {S : Finset V} (hS : S.card < tau H) :
    ∃ E ∈ H, Disjoint E S := by
  by_contra h
  push Not at h
  have hT : IsTransversal H S := by
    intro E hE
    have := h E hE
    rw [Finset.not_disjoint_iff] at this
    obtain ⟨x, hxE, hxS⟩ := this
    exact ⟨x, hxS, hxE⟩
  exact absurd (tau_le_card hT) (not_le.mpr hS)

theorem isTransversal_univ [Fintype V] {H : Finset (Finset V)}
    (hE : ∀ E ∈ H, E.Nonempty) : IsTransversal H Finset.univ := by
  intro E hE'
  obtain ⟨x, hx⟩ := hE E hE'
  exact ⟨x, Finset.mem_univ x, hx⟩

theorem tau_le_card_univ [Fintype V] {H : Finset (Finset V)}
    (hE : ∀ E ∈ H, E.Nonempty) : tau H ≤ Fintype.card V := by
  have := tau_le_card (isTransversal_univ hE)
  simpa using this

/-- Si `H` es no vacía, `τ(H) ≥ 1`. -/
theorem one_le_tau [Fintype V] {H : Finset (Finset V)} (hne : H.Nonempty)
    (hE : ∀ E ∈ H, E.Nonempty) : 1 ≤ tau H := by
  by_contra h
  push Not at h
  have h0 : tau H = 0 := by omega
  obtain ⟨E, hE'⟩ := hne
  -- el conjunto de tamaños alcanzables es no vacío, luego el ínfimo se alcanza
  have hmem : tau H ∈ {n : ℕ | ∃ X : Finset V, IsTransversal H X ∧ X.card = n} :=
    Nat.sInf_mem ⟨_, _, isTransversal_univ hE, rfl⟩
  obtain ⟨X, hX, hc⟩ := hmem
  rw [h0, Finset.card_eq_zero] at hc
  subst hc
  obtain ⟨x, hx, _⟩ := hX E hE'
  simp at hx

/-- `P₇` pasa a subfamilias. -/
theorem P7_mono {H F : Finset (Finset V)} (hP7 : P7 H) (hF : F ⊆ H) : P7 F :=
  fun S hS hS7 => hP7 S (hS.trans hF) hS7

/-- Coste de prohibir conjuntos de `Z` (§2, «Forbidding a set of low-degree points»): para todo
`W ⊆ Z` con `|W| ≤ k` hay un conjunto `Y` de a lo sumo `s` puntos que corta a toda arista
que corta a `W`. Una respuesta disjunta de `Y` no toca `W`. -/
def ForbidCost (H : Finset (Finset V)) (Z : Finset V) (k s : ℕ) : Prop :=
  ∀ W ⊆ Z, W.card ≤ k → ∃ Y : Finset V, Y.card ≤ s ∧ ∀ E ∈ H, (∃ x ∈ W, x ∈ E) → ∃ y ∈ Y, y ∈ E

/-- Con `Z = ∅` prohibir no cuesta nada (`s = 0`). -/
theorem forbidCost_empty (H : Finset (Finset V)) (k : ℕ) : ForbidCost H ∅ k 0 := by
  intro W hW _
  refine ⟨∅, by simp, fun E _ hEW => ?_⟩
  obtain ⟨x, hxW, -⟩ := hEW
  exact absurd (hW hxW) (Finset.notMem_empty x)

/-- Doble conteo: `∑_{v ∈ P} |A(v) ∩ J| = ∑_{i ∈ J} #{v ∈ P : i ∈ A(v)}`. -/
theorem double_count {ι β : Type*} [DecidableEq ι] (A : β → Finset ι) (P : Finset β)
    (J : Finset ι) :
    ∑ v ∈ P, (A v ∩ J).card = ∑ i ∈ J, (P.filter (fun v => i ∈ A v)).card := by
  calc ∑ v ∈ P, (A v ∩ J).card = ∑ v ∈ P, ∑ i ∈ J, if i ∈ A v then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    _ = ∑ i ∈ J, ∑ v ∈ P, if i ∈ A v then 1 else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_filter]

end Erdos644
