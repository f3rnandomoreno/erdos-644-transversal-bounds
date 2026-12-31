import ProjectionResistance
/-!
Consequences of the endpoint estimate for integer resistance and
for the support remaining after a veto. Work directed by Fernando
Moreno Ruiz. The dependency ProjectInput is explicit throughout.
-/

open Finset Cobertura ExteriorPressure
namespace ExteriorReview

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {Y Z : Finset α} {k T L c r : ℕ}

/-- The same integer is allowed as veto size and as the threshold
strictly exceeded by the exterior width of the reply. -/
theorem equal_threshold (proj : ProjectInput α) (hp : P7 H)
    (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k) (ny : Y.card ≤ k+T+c)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L) (small : c < L)
    (room : 8*L+12*c ≤ k) :
    Resiste {F | F ∈ H ∧ (L-c)/5 < (F \ Y).card} ((L-c)/5+1) := by
  intro Z hz
  obtain ⟨G, ⟨hg, bound⟩, dis⟩ :=
    resistance_range proj hp hr un ny margin surplus (r := (L-c)/5)
      (by omega) (by omega) Z hz
  exact ⟨G, ⟨hg, by omega⟩, dis⟩

/-- At the one-third resistance budget the escaping rows have
strictly more than one sixth of L-c exterior points. -/
theorem third_threshold (proj : ProjectInput α) (hp : P7 H)
    (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k) (ny : Y.card ≤ k+T+c)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L) (small : c < L)
    (room : 31*L+29*c ≤ 3*k) :
    Resiste {F | F ∈ H ∧ L < c+6*(F \ Y).card} ((L-c)/3+1) := by
  intro Z hz
  obtain ⟨G, ⟨hg, bound⟩, dis⟩ :=
    resistance_range proj hp hr un ny margin surplus (r := (L-c)/3)
      (by omega) (by omega) Z hz
  exact ⟨G, ⟨hg, by omega⟩, dis⟩

/-- A support after a veto pays only for veto points outside it.
The bound also applies if the displayed support is not minimal. -/
theorem support_after (proj : ProjectInput α) (hp : P7 H)
    (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L)
    (cost : Z.card+T+2*L ≤ k+2) (room : 4*Z.card+40*L ≤ 2*k+31)
    (inside : ∀ F ∈ H, Disjoint F Z → F ⊆ Y) :
    5*T ≤ 2*k+Y.card+(Z \ Y).card := by
  let K := {F | F ∈ H ∧ Disjoint F Z}
  have sub : K ⊆ H := fun _ h => h.1
  have ht : Resiste K (T - Z.card + 1) := residual hr le_rfl (by omega)
  have su (F : Finset α) (hf : F ∈ K) : F ⊆ Y \ Z ∧ F.card = k := by
    refine ⟨?_, un F hf.1⟩
    intro x h
    exact mem_sdiff.mpr ⟨inside F hf.1 hf.2 h, disjoint_left.mp hf.2 h⟩
  have low := capacity ht su (by omega)
  have f := card_sdiff_add_card_inter Y Z
  have g := card_sdiff_add_card_inter Z Y
  rw [inter_comm Z Y] at g
  let C := (Y \ Z).card - (k + (T-Z.card))
  have eq : (Y \ Z).card = k+(T-Z.card)+C := by unfold C; omega
  by_contra! no
  have loss : C < L := by omega
  obtain ⟨G, hg, bound⟩ := wide proj hp hr un sub ht eq.le margin surplus loss
    ⟨by omega, by omega⟩
  rw [sdiff_eq_empty_iff_subset.mpr (su G hg).1, card_empty] at bound
  omega

theorem support (proj : ProjectInput α) (hp : P7 H)
    (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L) (room : 40*L ≤ 2*k+31)
    (inside : ∀ F ∈ H, F ⊆ Y) :
    5*T ≤ 2*k+Y.card := by
  have result := support_after proj hp hr un margin surplus (Z := ∅)
    (by rw [card_empty]; omega) (by rw [card_empty]; omega)
    (Y := Y) (fun F f _ => inside F f)
  simpa using result

#print axioms equal_threshold
#print axioms third_threshold
#print axioms support_after
#print axioms support
end ExteriorReview
