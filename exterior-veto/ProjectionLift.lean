import ProjectionParameters
import ExteriorFinal

/-!
Independent extension of the veto argument in the project directed by
Fernando Moreno Ruiz. Projection lemma by López Sanz and OpenAI Codex,
as an explicit input. The original strict and weak lift estimates are
those of the exterior paper.
-/

open Finset Cobertura ExteriorPressure
namespace ExteriorReview

variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
    {Y S Z : Finset α} {k T t L C v n e i h c r : ℕ}

/-- A resistant family of positive rank cannot live on fewer than rank + budget points. -/
theorem capacity {l : ℕ} (ht : Resiste K (t+1))
    (un : ∀ F ∈ K, F ⊆ S ∧ F.card = l) (pos : 0 < l) : l+t ≤ S.card := by
  obtain ⟨B, bs, cb⟩ := exists_subset_card_eq (s := S) (n := min t S.card) (min_le_right _ _)
  obtain ⟨F, hf, dis⟩ := ht B (by omega)
  obtain ⟨fs, cf⟩ := un _ hf
  have card := card_le_card (union_subset fs bs)
  rw [card_union_of_disjoint dis] at card
  omega

/-- Two arbitrary traces meeting the forbidden interval contradict the appropriate lift. -/
theorem avoid_interval (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (sub : K ⊆ H) (ht : Resiste K (t+1))
    (esc : ∀ F ∈ K, (F \ S).card ≤ e) (ny : S.card ≤ k+t+C)
    (near : 2*T ≤ k+t+C+e+h) (space : 0 < C+e+h)
    (left : 2*k+e ≤ 2*T+i) (strict : e = 0 → 2*k < 2*T+i)
    (right : k+C+3*e+h+i ≤ 2*T)
    (pair : ∃ U ∈ traces K S (k-e), ∃ V ∈ traces K S (k-e), (U ∩ V).card = i) :
    False := by
  obtain ⟨U, ⟨uy, cu, A, ha, ua⟩, V, hv, eq⟩ := pair
  by_cases pos : 0 < e
  · have := strict_lift pos hp hr un sub ht esc ny (sub ha) uy cu ua hv
      (h := h) near (by omega) (by omega)
    omega
  · have := lift_gap hp hr un sub ht esc ny (sub ha) uy cu ua hv
      (h := h) near (by omega) (by omega)
    omega

/-- At the midpoint the positive-width conclusion gains two integer units over (9). -/
theorem strict_middle (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (sub : K ⊆ H) (ht : Resiste K (t+1))
    (esc : ∀ F ∈ K, (F \ S).card ≤ e) (ny : S.card ≤ k+t+C)
    (near : 2*T ≤ k+t+C+e) (pos : 0 < e)
    (pair : ∃ U ∈ traces K S (k-e), ∃ V ∈ traces K S (k-e),
      (U ∩ V).card = (k-(C+2*e))/2) :
    4*T+1 ≤ 3*k+C+4*e := by
  have tk := RankSharp.rank hp hr un
  by_contra! contra
  exact avoid_interval hp hr un sub ht esc ny (h := 0)
    near (by omega) (by omega) (by omega) (by omega) pair

/-- The extra loss h only occurs at zero total slack. -/
def unitLoss (C e : ℕ) := if C+e=0 then 1 else 0

def endpoint (k T C e : ℕ) := 2*T-(k+C+3*e+unitLoss C e)


#print axioms capacity
#print axioms avoid_interval
#print axioms strict_middle
end ExteriorReview
