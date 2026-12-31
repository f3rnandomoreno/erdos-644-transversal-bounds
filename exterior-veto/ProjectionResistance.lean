import ProjectionCost

/-!
Resistance of exterior rows under a prescribed veto. Only the
prescribed-intersection lemma of López Sanz and OpenAI Codex,
expressed by ProjectInput, is supplied in ProjectionGrowth.lean.
-/

open Finset Cobertura ExteriorPressure
namespace ExteriorReview

variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
    {Y S Z : Finset α} {k T t L C v n e i h c r : ℕ}

set_option maxHeartbeats 1300000 in
theorem wide (proj : ProjectInput α) (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (sub : K ⊆ H) (ht : Resiste K (T-v+1))
    (ny : S.card ≤ k+(T-v)+C)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L) (loss : C < L)
    (room : v+2*C+T ≤ k ∧ 4*v+31*C+9*L ≤ 2*k) :
    ∃ G ∈ K, L+1 ≤ C + 4*(G \ S).card := by
  let e := (L-C)/4
  by_contra! no
  have esc : ∀ F ∈ K, (F \ S).card ≤ e := by
    intro F hf
    have := no F hf
    unfold e
    omega
  have pos : 0 < k-e := by unfold e; omega
  have rt : Resiste (traces K S (k-e)) (T-v+1) :=
    project ht (fun F f => un F (sub f)) esc
  have ru : ∀ U ∈ traces K S (k-e), U ⊆ S ∧ U.card = k-e :=
    fun U u => ⟨u.1, u.2.1⟩
  have cap := capacity rt ru pos
  have test := endpoint_range margin surplus loss (e := e) rfl cap ny room
  have pair := proj _ _ _ _ _ ru rt cap test
  have cost := (upper_price margin loss (show 4*e+C ≤ L by unfold e; omega) room).1
  clear room no
  refine avoid_interval hp hr un sub ht esc ny (h := unitLoss C e) ?_ ?_ ?_ ?_ ?_ pair
  all_goals simp only [endpoint, unitLoss, e]; split <;> omega

set_option maxHeartbeats 1300000 in
theorem escaping (proj : ProjectInput α) (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (ny : Y.card ≤ k+T+c)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L) (loss : c + (Z \ Y).card < L)
    (room : Z.card+2*(c+(Z \ Y).card)+T ≤ k ∧
      4*Z.card+31*(c+(Z \ Y).card)+9*L ≤ 2*k) :
    ∃ G ∈ H, Disjoint G Z ∧ L+1 ≤ c + (Z \ Y).card + 4*(G \ Y).card := by
  let K := {F | F ∈ H ∧ Disjoint F Z}
  have sub : K ⊆ H := fun _ h => h.1
  have ht : Resiste K (T - Z.card + 1) := residual hr le_rfl (by omega)
  have f := card_sdiff_add_card_inter Y Z
  have g := card_sdiff_add_card_inter Z Y
  rw [inter_comm Z Y] at g
  have cy : (Y \ Z).card ≤ k+(T-Z.card)+(c+(Z \ Y).card) := by omega
  obtain ⟨G, hg, bound⟩ := wide proj hp hr un sub ht cy margin surplus loss room
  have same : G \ (Y \ Z) = G \ Y := by
    ext x
    by_cases xg : x ∈ G
    · have nz : x ∉ Z := disjoint_left.mp hg.2 xg
      simp [xg, nz]
    · simp [xg]
  exact ⟨G, hg.1, hg.2, same ▸ bound⟩

theorem resistance_range (proj : ProjectInput α) (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (ny : Y.card ≤ k+T+c)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L) (loss : c + r < L)
    (room : 35*r+31*c+9*L ≤ 2*k) :
    Resiste {F | F ∈ H ∧ L+1 ≤ c + r + 4*(F \ Y).card} (r+1) := by
  intro Z hz
  have := card_le_card (show Z \ Y ⊆ Z from sdiff_subset)
  obtain ⟨G, hg, dis, wide⟩ := escaping proj hp hr un ny margin surplus (Z := Z)
    (by omega) ⟨by omega, by omega⟩
  exact ⟨G, ⟨hg, by omega⟩, dis⟩

theorem resistant (proj : ProjectInput α) (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (ny : Y.card ≤ k+T+c)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L) (loss : c + r < L)
    (room : 22*L ≤ k) :
    Resiste {F | F ∈ H ∧ L+1 ≤ c + r + 4*(F \ Y).card} (r+1) :=
  resistance_range proj hp hr un ny margin surplus loss (by omega)

theorem internal (proj : ProjectInput α) (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (ny : Y.card ≤ k+T)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L)
    (room : 8*L ≤ k) (zy : Z ⊆ Y) (cost : Z.card + T ≤ k) :
    ∃ G ∈ H, Disjoint G Z ∧ L+1 ≤ 4*(G \ Y).card := by
  have z : (Z \ Y).card = 0 := by rw [sdiff_eq_empty_iff_subset.mpr zy, card_empty]
  obtain ⟨G, hg, dis, wide⟩ := escaping proj hp hr un (c := 0) ny margin surplus
    (Z := Z) (by omega) ⟨by omega, by omega⟩
  exact ⟨G, hg, dis, by omega⟩

#print axioms wide
#print axioms escaping
#print axioms resistance_range
#print axioms resistant
#print axioms internal
end ExteriorReview
