import ProjectionGrowth
import ChordBound

/- Transferring the prescribed-intersection obstruction to the ordered
weights on a proposed support. Fernando Moreno Ruiz, R9. OpenAI Codex. -/

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J G Z : Finset α} {k T w B : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

variable {Y : Finset α} {l c r : ℕ} {b t : ℚ}

theorem projected_cap (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (ny : Y.card ≤ k+T+c)
    (margin : 4*T = 3*k+l) (surplus : 2 ≤ l) (loss : c < l) (zy : Z ⊆ Y)
    (room : Z.card+2*c+T ≤ k ∧ 4*Z.card+31*c+9*l ≤ 2*k)
    (covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x)
    (outer : ∀ F ∈ H, (∑ x ∈ F \ Y, ω x) ≤ b)
    (tn : 0 ≤ t) (cap : ∀ x ∈ Y \ Z, ω x ≤ t) :
    4 * (1 - b) ≤ (4 * (k : ℚ) - l + c - 1) * t := by
  have zz : (Z \ Y).card = 0 := by rw [sdiff_eq_empty_iff_subset.mpr zy, card_empty]
  obtain ⟨G,hg,miss,wide⟩ := ExteriorGrowth.escaping hp hr un ny margin surplus (Z := Z)
    (by omega) ⟨by omega,by omega⟩
  have pay := mass_le (A := G ∩ Y) (ω := ω) (μ := t) (fun x hx =>
    cap x (mem_sdiff.mpr ⟨(mem_inter.mp hx).2,disjoint_left.mp miss (mem_inter.mp hx).1⟩))
  have eq := sum_sdiff (f := ω) (show G ∩ Y ⊆ G from inter_subset_left ..)
  rw [sdiff_inter_self_left] at eq
  have size := card_inter_add_card_sdiff G Y
  rw [un G hg] at size
  have count : 4 * ((G ∩ Y).card : ℚ) + l + 1 ≤ 4 * k + c :=
    by exact_mod_cast (show 4*(G ∩ Y).card + l + 1 ≤ 4*k+c by omega)
  linarith only [mul_le_mul_of_nonneg_right count tn, eq, pay, covers G hg, outer G hg]

theorem many_heavy (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (ny : Y.card ≤ k+T+c)
    (margin : 4*T = 3*k+l) (surplus : 2 ≤ l) (loss : c < l)
    (room : r+2*c+T ≤ k ∧ 4*r+31*c+9*l ≤ 2*k)
    (covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x)
    (outer : ∀ F ∈ H, (∑ x ∈ F \ Y, ω x) ≤ b)
    (tn : 0 ≤ t) (cheap : (4 * (k : ℚ) - l + c - 1) * t < 4 * (1 - b)) :
    r < (Y.filter (fun x => t < ω x)).card := by
  by_contra! no
  apply cheap.not_ge
  refine projected_cap hp hr un ny margin surplus loss (filter_subset (fun x => t < ω x) Y)
    ⟨by omega, by omega⟩ covers outer tn ?_
  intro x hx
  obtain ⟨xy,n⟩ := mem_sdiff.mp hx
  exact le_of_not_gt (fun h => n (mem_filter.mpr ⟨xy,h⟩))

#print axioms projected_cap
#print axioms many_heavy
end CoverWeights.Chord
