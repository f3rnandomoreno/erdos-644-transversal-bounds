import ExteriorTrace

/-!
Repeated use of the forbidden interval on traces. The same part of
the intersection is vetoed for both rows after the interval widens.
Project directed by Fernando Moreno Ruiz, R9 review by OpenAI Codex.
-/
open Finset Cobertura ExteriorPressure
namespace SharedTrace
variable {α : Type*} [DecidableEq α] {R : Set (Finset α)}
    {U W Y : Finset α} {l t a m r b : ℕ}

/-- A veto inside the common part shortens two rows at once. -/
theorem common (rt : Resiste R (t + 1)) (ur : ∀ F ∈ R, F.card = l)
    (inside : ∀ F ∈ R, F ⊆ Y) (ny : Y.card ≤ l + t + r)
    (hu : U ∈ R) (hw : W ∈ R) (both : b ≤ (U ∩ W).card) (cost : b ≤ t) :
    ∃ G ∈ R, (U ∩ G).card + b ≤ l ∧ (W ∩ G).card + b ≤ l ∧
      (l ≤ (U ∩ G).card + (W ∩ G).card ∨
       2 * l ≤ (U ∩ G).card + (W ∩ G).card + (U ∩ W).card + b + r) := by
  obtain ⟨C, sub, eq⟩ := exists_subset_card_eq both
  have er : ∀ F ∈ R, (F \ Y).card ≤ 0 := by
    intro F hf
    rw [sdiff_eq_empty_iff_subset.mpr (inside F hf), card_empty]
  obtain ⟨G, hg, gc, disj⟩ := fill rt er (U ∪ W) C (by omega)
  have cut {V : Finset α} (hv : V ∈ R) (cv : C ⊆ V) :
      (V ∩ G).card + b ≤ l := by
    have incl : V ∩ G ⊆ V \ C := fun _ h =>
      mem_sdiff.mpr ⟨(mem_inter.mp h).1, disjoint_left.mp gc (mem_inter.mp h).2⟩
    have := card_le_card incl
    rw [card_sdiff_of_subset cv, ur V hv] at this
    have := (card_le_card cv).trans (ur V hv).le
    omega
  refine ⟨G, hg, cut hu (sub.trans inter_subset_left),
    cut hw (sub.trans inter_subset_right), ?_⟩
  have len := card_union_add_card_inter U W
  rw [ur U hu, ur W hw] at len
  have sum := card_union_add_card_inter (U ∪ W) G
  rw [union_inter_distrib_right, ur G hg] at sum
  have := card_union_le (U ∩ G) (W ∩ G)
  rw [union_eq_right.mpr (union_subset (inside U hu) (inside W hw))] at disj
  omega

set_option maxHeartbeats 600000 in
/-- A forbidden interval (m,a] is incompatible with a covering family
when its length exceeds half the number of unchosen points. -/
theorem interval (rt : Resiste R (t + 1)) (ur : ∀ F ∈ R, F.card = l)
    (inside : ∀ F ∈ R, F ⊆ Y) (ny : Y.card ≤ l + t + r)
    (balance : l = a + m + r) (space : a + r ≤ t)
    (width : 2 * m + r < 2 * a)
    (gap : ∀ U ∈ R, ∀ W ∈ R, (U ∩ W).card ≤ a → (U ∩ W).card ≤ m) :
    False := by
  have er : ∀ F ∈ R, (F \ Y).card ≤ 0 := by
    intro F hf
    rw [sdiff_eq_empty_iff_subset.mpr (inside F hf), card_empty]
  have block (U : Finset α) (hu : U ∈ R) (W : Finset α) (hw : W ∈ R)
      (lo : 2 * (m + r) ≤ (U ∩ W).card + t)
      (hi : (U ∩ W).card ≤ m + r) : False := by
    obtain ⟨G, hg, gu, gw, sum⟩ :=
      two rt ur er ny (ur U hu) (er U hu) hw (a := a) (b := a)
        (by omega) (by omega) (by omega)
    have h1 := gap U hu G hg gu
    have h2 := gap W hw G hg gw
    omega
  have wider (U : Finset α) (hu : U ∈ R) (W : Finset α) (hw : W ∈ R)
      (hi : (U ∩ W).card ≤ m + r) : (U ∩ W).card ≤ m := by
    by_contra! h
    have : a < (U ∩ W).card := lt_of_not_ge (fun z => not_le.mpr h (gap U hu W hw z))
    exact block U hu W hw (by omega) hi
  obtain ⟨U, hu, _⟩ := rt ∅ (by simp)
  by_cases short : a ≤ m + 1
  · obtain ⟨W, hw, hi, lo⟩ :=
      one rt ur er ny (ur U hu) (er U hu) (a := m + r) (by omega) (by omega)
    exact block U hu W hw (by omega) hi
  obtain ⟨W, hw, hi, lo⟩ :=
    one rt ur er ny (ur U hu) (er U hu) (a := m + r + 1) (by omega) (by omega)
  have large : m + r < (U ∩ W).card := by
    by_contra! z
    have := wider U hu W hw z
    omega
  by_cases big : a ≤ (U ∩ W).card
  · obtain ⟨G, hg, gu, gw, sum⟩ := common rt ur inside ny hu hw big (by omega)
    have h1 := wider U hu G hg (by omega)
    have h2 := wider W hw G hg (by omega)
    omega
  have := gap U hu W hw (by omega)
  omega

#print axioms common
#print axioms interval
end SharedTrace
