import ExteriorMiddle
import Balanced

/-!
Applying the balanced confinement bound without a positive minimum.
This combines Balanced.triple and PairGap.contact in the argument of
Extension.price from the confinement paper of Fernando Moreno Ruiz.
-/
open Finset Cobertura
namespace ExteriorPressure
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {A B W Y : Finset α} {T k N ρ s l h e : ℕ}

private theorem profile (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (margin : 3 * k + 2 ≤ 4 * T)
    (a : A ∈ H)
    (bound : ∀ B ∈ H, ∀ C ∈ H, ∀ D ∈ H,
      Disjoint C (A ∩ B) → (A ∪ B ∪ C ∪ D).card ≤ N)
    (price : 23 * N + 13 * k ≤ 71 * T + 9 ∨
      32 * N + 19 * k < 100 * T + 13)
    (room : 2 * N ≤ 3 * k + T) :
    ∃ (ρ s h e : ℕ) (Y W : Finset α), k + T + ρ = N ∧
      s + k + ρ = 2 * T ∧ 2 * s + h = k ∧ 0 < h ∧
      2 * e + 5 ≤ 5 * h ∧ Y.card + e = N ∧ k + T ≤ Y.card ∧
      A ⊆ Y ∧ W ∈ H ∧ W ⊆ Y ∧ (A ∩ W).card ≤ s ∧ s ≤ (A ∩ W).card + ρ ∧
      ∀ F ∈ H, (F \ Y).card ≤ e := by
  have tk := RankSharp.rank hp hr un
  obtain ⟨B, b, ab⟩ := Spreading.distant hr un tk a
  obtain ⟨U, u, V, v, z, large⟩ := Spreading.wide_four hp hr un margin tk a b (by omega)
  have old := bound B b U u V v (disjoint_iff_inter_eq_empty.mpr (by rw [inter_comm]; exact z))
  let ρ := N - (k + T)
  have n : k + T + ρ = N := by unfold ρ; omega
  let s := 2 * T - k - ρ
  let l := T + s - k
  let h := 2 * ρ + 3 * k - 4 * T
  have e1 : s + k + ρ = 2 * T := by unfold s; omega
  have e2 : k + l = T + s := by unfold l; omega
  have e3 : 2 * s + h = k := by unfold h; omega
  have p : Confinement.Scope H A k T ρ s l h := by
    refine ⟨un, hp, hr, ?_, by omega, by omega, e2, e1, ⟨by omega, by omega⟩,
      by omega, by omega, by omega, by omega⟩
    intro F C D f c d fc
    rw [n]
    exact bound F f C c D d fc
  obtain ⟨W, w, wp, aw, lo, full⟩ := Balanced.triple p margin a b ab (by omega)
  let Y := A ∪ B ∪ W
  have wide (F : Finset α) (f : F ∈ H) : (Y ∪ F).card ≤ N := bound B b W w F f wp
  have length : k + T ≤ Y.card := by
    have := card_union_add_card_inter A B
    have ka := un _ a
    have kb := un _ b
    have includeAB := card_le_card (show A ∪ B ⊆ Y from subset_union_left)
    omega
  have upper : Y.card ≤ N := (card_le_card subset_union_left).trans (wide _ w)
  change 2 * (k + T + ρ) + 5 ≤ 2 * Y.card + 5 * h at full
  refine ⟨ρ, s, h, N - Y.card, Y, W, n, e1, e3, by omega, by omega, by omega,
    length, subset_union_left.trans subset_union_left, w, subset_union_right, aw, lo, ?_⟩
  intro F f
  have join := wide F f
  have count := card_sdiff_add_card F Y
  rw [union_comm F] at count
  omega

set_option maxHeartbeats 850000 in
/-- The balanced estimate 2e+5 ≤ 5h in the ordinary two-block
argument improves the short-range coefficient from 14/27 to 12/23. -/
theorem four_price (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (a : A ∈ H)
    (bound : ∀ B ∈ H, ∀ C ∈ H, ∀ D ∈ H,
      Disjoint C (A ∩ B) → (A ∪ B ∪ C ∪ D).card ≤ N) :
    71 * T + 9 < 23 * N + 13 * k ∨ 3 * k + T < 2 * N := by
  by_contra! no
  obtain ⟨price, room⟩ := no
  obtain ⟨ρ, s, h, e, Y, W, n, e1, e3, pos, full, fill, lower, ay, w, wy, aw, lo, esc⟩ :=
    profile hp hr un margin a bound (.inl price) room
  let R := s - e
  have size : R + e = s := by unfold R; omega
  have cy : Y.card ≤ k + T + (ρ - e) := by omega
  obtain ⟨G, g, alt⟩ := PairGap.contact (R := R) hr un a w ay wy cy esc
    (by omega) (by omega) (by omega)
  rcases alt with ⟨low, high⟩ | ⟨low, high⟩
  · exact PairGap.interior_forbidden hp hr un a g ay cy esc
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact PairGap.interior_forbidden hp hr un w g wy cy esc
      (by omega) (by omega) (by omega) (by omega) (by omega)

/-- No condition on the minimum of the six-row lists is required. -/
theorem four (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (a : A ∈ H) (range : 119 * T + 18 ≤ 95 * k) :
    ∃ B ∈ H, ∃ C ∈ H, ∃ D ∈ H, A ∩ B ∩ C = ∅ ∧
      71 * T + 9 < 23 * (A ∪ B ∪ C ∪ D).card + 13 * k := by
  by_contra! no
  let N := (71 * T + 9 - 13 * k) / 23
  have bound : ∀ B ∈ H, ∀ C ∈ H, ∀ D ∈ H,
      Disjoint C (A ∩ B) → (A ∪ B ∪ C ∪ D).card ≤ N := by
    intro B b C c D d bc
    have := no B b C c D d (disjoint_iff_inter_eq_empty.mp bc.symm)
    unfold N
    omega
  have := four_price hp hr un margin a bound
  unfold N at *
  omega

/-- Exactly the numerical range of the two published projection
lemmas specialized to the traces required here. This hypothesis is
explicit, and is separate from the unconditional result above. -/
def ProjectionInput (H : Set (Finset α)) (k T : ℕ) : Prop :=
  ∀ (Y : Finset α) (e C : ℕ), e < k → Y.card = k + T + C →
    (∀ D ∈ H, (D \ Y).card ≤ e) →
    120 * (C + e) + 48 ≤ 11 * (k - e) → 3 * k + C + 2 ≤ 4 * T + 2 * e →
    ∃ U ∈ traces H Y (k - e), ∃ V ∈ traces H Y (k - e),
      (U ∩ V).card = (k - (C + 2 * e)) / 2

set_option maxHeartbeats 850000 in
theorem four_projection (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (a : A ∈ H)
    (range : 24 * T + 12 ≤ 19 * k) (proj : ProjectionInput H k T) :
    ∃ B ∈ H, ∃ C ∈ H, ∃ D ∈ H, A ∩ B ∩ C = ∅ ∧
      100 * T + 13 ≤ 32 * (A ∪ B ∪ C ∪ D).card + 19 * k := by
  by_contra! no
  let N := (100 * T + 12 - 19 * k) / 32
  have bound : ∀ B ∈ H, ∀ C ∈ H, ∀ D ∈ H,
      Disjoint C (A ∩ B) → (A ∪ B ∪ C ∪ D).card ≤ N := by
    intro B b C c D d bc
    have := no B b C c D d (disjoint_iff_inter_eq_empty.mp bc.symm)
    unfold N
    omega
  have price : 32 * N + 19 * k < 100 * T + 13 := by unfold N; omega
  obtain ⟨ρ, s, h, e, Y, W, n, e1, e3, pos, full, fill, lower, ay, w, wy, aw, lo, esc⟩ :=
    profile hp hr un margin a bound (.inr price) (by omega)
  have cut : 120 * ((ρ - e) + e) + 48 ≤ 11 * (k - e) := by omega
  have test := proj Y e (ρ - e) (by omega) (by omega) esc cut
  have bill := transfer hp hr un (Set.Subset.refl H) hr esc
    (c := ρ - e) (by omega) (by omega) test
  clear test proj
  omega

#print axioms four_price
#print axioms four
#print axioms four_projection
end ExteriorPressure
