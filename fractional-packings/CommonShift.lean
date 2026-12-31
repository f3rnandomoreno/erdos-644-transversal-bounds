import CommonResidual

/- Removing h heavy points buys a residual minimum while preserving
a quantitative part of the integral excess. R9, Fernando Moreno Ruiz
and OpenAI Codex. -/

open Finset Cobertura Seis Presion
namespace CoverWeights.Common

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V X Y A F S : Finset α} {k T n : ℕ} {M δ : ℚ} {ω : α → ℚ}
    {R : Lista α}

variable {μ : ℚ}

theorem Head.rank (D : Head V X ω μ) (C : Bill H V ω M) (hf : F ∈ H)
    (miss : Disjoint F X) (un : ∀ F ∈ H, F.card = k) : 1 ≤ k * μ := by
  have cap := mass_le (A := F) (ω := ω) (μ := μ) (fun x hx =>
    D.upper x (mem_sdiff.mpr ⟨C.inside _ hf hx,disjoint_left.mp miss hx⟩))
  rw [un F hf] at cap
  exact (C.covers _ hf).trans cap

theorem Head.near (D : Head V X ω μ) (C : Bill H V ω M)
    (rows : ∀ i, R i ∈ H) (miss : ∀ i, Disjoint (R i) X) (un : ∀ F ∈ H, F.card = k)
    (bound : M ≤ 2+δ) (nd : 0 ≤ δ) :
    3 * (X.card : ℚ) ≤ excess R + 3 * k * δ := by
  have pos := D.rank C (rows 0) (miss 0) un
  have step := mul_le_mul_of_nonneg_right pos nd
  have cost := D.six C rows miss
  by_contra! no
  have p : 0 < μ := by
    by_contra! fail
    linarith only [pos,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) fail]
  linarith only [mul_lt_mul_of_pos_right no p,cost,step,bound,D.payment]

theorem Head.remove (D : Head V X ω μ) (C : Bill H V ω M) (hf : F ∈ H)
    (miss : Disjoint F X) (un : ∀ F ∈ H, F.card = k) :
    Bill {G | G ∈ H ∧ Disjoint G X} (V \ X) ω (M - ∑ x ∈ X, ω x) ∧
    (X.card : ℚ) ≤ k * (∑ x ∈ X, ω x) := by
  refine ⟨⟨?_,fun x hx => C.nonneg _ (mem_sdiff.mp hx).1,fun G g => C.covers G g.1,?_⟩,?_⟩
  · intro G g x hx
    exact mem_sdiff.mpr ⟨C.inside _ g.1 hx,disjoint_left.mp g.2 hx⟩
  · linarith only [C.total, sum_sdiff (f := ω) D.inside]
  · linarith only [mul_le_mul_of_nonneg_left (D.rank C hf miss un) (Nat.cast_nonneg X.card),
      mul_le_mul_of_nonneg_left D.payment (Nat.cast_nonneg k)]

def residual (H : Set (Finset α)) (X : Finset α) :=
  {G | G ∈ H ∧ Disjoint G X}

theorem reduce (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (tk : T ≤ k) (C : Bill H V ω M) (fit : 3*k+8*n ≤ 4*T)
    (mass : 3 * (k : ℚ) * (M-2) ≤ 2*n) :
    ∃ X : Finset α, X.card = n ∧ P7 (residual H X) ∧
      Resiste (residual H X) (T-n+1) ∧ 3*k+4*n ≤ 4*(T-n) ∧
      (∃ m : ℚ, Bill (residual H X) (V \ X) ω m ∧ 3 * k * (2-m) ≥ n) ∧
      (∃ R : Lista α, Minima (residual H X) R ∧ n ≤ (quad R).card) ∧
      ∀ R : Lista α, (∀ i, R i ∈ residual H X) → n ≤ excess R := by
  obtain ⟨F,hf,_⟩ := hr ∅ (by simp)
  have size := card_le_card (C.inside F hf)
  rw [un F hf] at size
  obtain ⟨X,μ,cx,D⟩ := head_exists C (show n ≤ V.card by omega)
  have small : residual H X ⊆ H := fun _ h => h.1
  have hres : Resiste (residual H X) (T-n+1) := by
    intro W hw
    obtain ⟨G,hg,miss⟩ := hr (W ∪ X) (by have := card_union_le W X; omega)
    exact ⟨G,⟨hg,(disjoint_union_right.mp miss).2⟩,(disjoint_union_right.mp miss).1⟩
  have pay (R : Lista α) (rows : ∀ i, R i ∈ residual H X) : n ≤ excess R := by
    have cap : M ≤ 2 + max (M-2) 0 := by linarith only [le_max_left (M-2) 0]
    have height : 3 * (k : ℚ) * max (M-2) 0 ≤ 2*n := by
      rcases le_total (M-2) 0 with low | high
      · rw [max_eq_right low, mul_zero]; exact mul_nonneg (by decide) (Nat.cast_nonneg _)
      · rw [max_eq_left high]; exact mass
    have q := D.near C (fun i => (rows i).1) (fun i => (rows i).2) un cap (le_max_right _ _)
    rw [cx] at q
    exact_mod_cast (show (n : ℚ) ≤ excess R by linarith only [height,q])
  obtain ⟨G,hg,_⟩ := hres ∅ (by simp)
  obtain ⟨cover,cost⟩ := D.remove C hg.1 hg.2 un
  rw [cx] at cost
  obtain ⟨R,mn⟩ := existe hres (fun A ha => un A ha.1) (by omega)
  refine ⟨X,cx,fun L ls card => hp L (ls.trans small) card,hres,by omega,
    ⟨_,cover,?_⟩,⟨R,mn,?_⟩,pay⟩
  · linarith only [mass,cost]
  · rw [← excess_quad mn.1]
    exact pay R mn.1.1

#print axioms Head.rank
#print axioms Head.near
#print axioms Head.remove
#print axioms reduce
end CoverWeights.Common
