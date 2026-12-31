import ChordBound
import ExteriorFinal

/- Fernando Moreno Ruiz, R9. OpenAI Codex.
Two interior vetoes and the exterior price for an enlarged core. -/

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J G Z : Finset α} {k T w B : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

/-- A veto in the anchor and a prescribed veto in the head force a large first escape. -/
theorem first_escape (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (D : Frame H k T V ω A L μ w) (tk : T ≤ k)
    (tight : 3 * k + 2 * w + 2 ≤ 4 * T)
    (cut : B = (4 * T - 2 * k - 2 * w - 1) / 2)
    (il : I ⊆ L) (ci : I.card = T - B) :
    ∃ F ∈ H, Disjoint F I ∧ 8 * T ≤ 6 * k + 4 * w + 2 + (F \ (A ∪ L)).card := by
  have bound := anchored_of_P7 hp hr un tk (by omega) D.anchor subset_union_left
    D.core_card D.exterior
  obtain ⟨J, ja, cj⟩ := exists_subset_card_eq (s := A) (n := B) (by rw [D.size]; omega)
  obtain ⟨F, hf, miss⟩ := hr (I ∪ J) (by have := card_union_le I J; omega)
  obtain ⟨fi, fj⟩ := disjoint_union_right.mp miss
  have incl : J ⊆ A \ F := fun _ hx =>
    mem_sdiff.mpr ⟨ja hx, fun xf => disjoint_left.mp fj xf hx⟩
  have fl : F ∩ L ⊆ L \ I := fun _ hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun xi => disjoint_left.mp fi (mem_inter.mp hx).1 xi⟩
  have flb := card_le_card fl
  rw [card_sdiff_of_subset il, D.count, ci] at flb
  have := card_le_card incl
  have lost := D.lost (un F hf)
  have esc := D.exterior F hf
  refine ⟨F, hf, fi, ?_⟩
  by_contra! no
  have price := tolerant_of_P7 hp hr un tk D.anchor subset_union_left
    D.core_card D.exterior hf (η := 4 * T - 3 * k - 2 * w - 1)
    (by omega) (by omega) (by omega)
  omega

/-- All of F is added to the old core. Only the p newly added points are charged.
The second veto lies in L, so neither the anchor nor the exterior pays for it. -/
theorem further_escape (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (D : Frame H k T V ω A L μ w) (rk : 3 * k + 2 ≤ 4 * T)
    (F : Finset α) (zl : Z ⊆ L) (cz : T + Z.card ≤ k) :
    ∃ G ∈ H, Disjoint G Z ∧
      8 * T ≤ 6 * k + 3 * (F \ (A ∪ L)).card + 8 * (G \ (A ∪ L ∪ F)).card := by
  have site : (A ∪ L ∪ F).card ≤ k + T + (F \ (A ∪ L)).card := by
    have := card_sdiff_add_card F (A ∪ L)
    rw [union_comm F, D.core_card] at this
    omega
  obtain ⟨G, hg, dis, h⟩ := ExteriorPressure.robust hp hr un rk site cz
  have bill := h A D.anchor
  have zy : Z ⊆ A ∪ L ∪ F := zl.trans (subset_union_right.trans subset_union_left)
  have ay : A ⊆ (A ∪ L ∪ F) \ Z := fun _ x =>
    mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _ x),
      fun z => disjoint_left.mp D.separated x (zl z)⟩
  rw [sdiff_eq_empty_iff_subset.mpr zy, sdiff_eq_empty_iff_subset.mpr ay, card_empty] at bill
  exact ⟨G, hg, dis, by omega⟩

#print axioms first_escape
#print axioms further_escape
end CoverWeights.Chord
