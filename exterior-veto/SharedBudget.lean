import SharedTrace
import ExteriorVeto
import RankSharp
import Mathlib.Data.Nat.Find

/-!
Cost of an arbitrary veto with a second budget. The excess of the
support no longer reduces the basic admissible size of the veto.
-/
open Finset Cobertura ExteriorPressure
namespace SharedTrace
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
    {Y Z : Finset α} {k T t e c : ℕ}

theorem price (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (sub : K ⊆ H) (ht : Resiste K (t + 1))
    (near : 2 * T ≤ k + t + c + e) (room : 2 * T ≤ k + t + 2 * e)
    (esc : ∀ F ∈ K, (F \ Y).card ≤ e) (ny : Y.card ≤ k + t + c) :
    8 * T ≤ 6 * k + 3 * c + 9 * e := by
  have tk := RankSharp.rank hp hr un
  by_contra! h
  let C := if c + e = 0 then 1 else c
  have adj : c ≤ C ∧ 0 < C + e ∧ 6 * k + 3 * C + 9 * e < 8 * T := by
    unfold C
    split <;> omega
  let a := 2 * T - (k + C + 3 * e)
  let m := 2 * (k - T) + e
  have cut : a + k + C + 3 * e = 2 * T := by unfold a; omega
  have low : 2 * T + m = 2 * k + e := by unfold m; omega
  let R := traces K Y (k - e)
  have rt : Resiste R (t + 1) := project ht (fun F f => un F (sub f)) esc
  have ur : ∀ F ∈ R, F.card = k - e := fun _ f => f.2.1
  have yr : ∀ F ∈ R, F ⊆ Y := fun _ f => f.1
  have ny' : Y.card ≤ k + t + C := by omega
  refine interval rt ur yr (a := a) (m := m) (r := C + e)
    (by omega) (by omega) (by omega) (by omega) ?_
  rintro U ⟨uy, cu, A, ha, ua⟩ W hw uw
  have upper := lift_gap hp hr un sub ht esc ny' (sub ha) uy cu ua hw
    (h := 0) (by omega) (by omega) (by omega)
  omega

/-- Veto Z and require a row that omits Z and has more than e exterior points. -/
theorem escape (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (ny : Y.card ≤ k + T + c)
    (cost : Z.card ≤ T) (near : T + Z.card ≤ k + c + (Z \ Y).card + e)
    (room : T + Z.card ≤ k + 2 * e)
    (excess : 6 * k + 3 * (c + (Z \ Y).card) + 9 * e < 8 * T) :
    ∃ G ∈ H, Disjoint G Z ∧ e < (G \ Y).card := by
  let K := {F | F ∈ H ∧ Disjoint F Z}
  have sub : K ⊆ H := fun _ h => h.1
  have ht : Resiste K (T - Z.card + 1) := residual hr le_rfl cost
  by_contra! no
  have esc : ∀ F ∈ K, (F \ (Y \ Z)).card ≤ e := by
    intro F hf
    have same : F \ (Y \ Z) = F \ Y := by
      ext x
      by_cases xf : x ∈ F
      · have xz := disjoint_left.mp hf.2 xf
        simp [xf, xz]
      · simp [xf]
    rw [same]
    exact no F hf.1 hf.2
  have sy := card_sdiff_add_card_inter Y Z
  have sz := card_sdiff_add_card_inter Z Y
  rw [inter_comm Z Y] at sz
  exact not_le.mpr excess (price hp hr un margin sub ht (by omega) (by omega) esc (by omega))

theorem witness (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (ny : Y.card ≤ k + T + c)
    (cost : T + Z.card ≤ k) :
    ∃ G ∈ H, Disjoint G Z ∧
      8 * T ≤ 6 * k + 3 * (c + (Z \ Y).card) + 9 * (G \ Y).card := by
  obtain ⟨F, hf, fz⟩ := hr Z (by omega)
  by_cases small : 8 * T ≤ 6 * k + 3 * (c + (Z \ Y).card)
  · exact ⟨F, hf, fz, by omega⟩
  let e := (8 * T - (6 * k + 3 * (c + (Z \ Y).card) + 1)) / 9
  obtain ⟨G, hg, gz, wide⟩ := escape hp hr un margin ny (Z := Z) (e := e)
    (by omega) (by omega) (by omega) (by unfold e; omega)
  exact ⟨G, hg, gz, by unfold e at wide; omega⟩

#print axioms price
#print axioms escape
#print axioms witness
end SharedTrace
