import SharedQuartet
import ExteriorMixed
import Mathlib.Data.Nat.Find

open Finset Cobertura Seis
namespace ExteriorPressure
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
    {A W G Y : Finset α} {T t k e p n a b : ℕ}
variable {Z : Finset α} {c : ℕ}

private theorem peak (un : ∀ F ∈ K, F.card = k) (t : ℕ)
    (ht : Resiste K (t + 1)) (Y : Finset α) :
    ∃ G ∈ K, ∀ F ∈ K, (F \ Y).card ≤ (G \ Y).card := by
  classical
  obtain ⟨A, ha, _⟩ := ht ∅ (by simp)
  let P := fun i : ℕ => ∃ F ∈ K, (F \ Y).card = i
  have cap (F : Finset α) (hf : F ∈ K) : (F \ Y).card ≤ k :=
    (card_le_card sdiff_subset).trans (un F hf).le
  obtain ⟨G, hg, eq⟩ := Nat.findGreatest_spec (P := P) (cap A ha) ⟨A, ha, rfl⟩
  refine ⟨G, hg, ?_⟩
  intro F hf
  rw [eq]
  exact Nat.le_findGreatest (P := P) (cap F hf) ⟨F, hf, rfl⟩

private theorem after_veto (Y : Finset α) (miss : Disjoint G Z) :
    G \ (Y \ Z) = G \ Y := by
  ext x
  by_cases g : x ∈ G
  · have nz : x ∉ Z := disjoint_left.mp miss g
    simp [g, nz]
  · simp [g]

set_option maxHeartbeats 900000 in
/-- One escaping row works simultaneously for every choice of outer anchor.
Only exterior veto points enter the first price. Interior ones can change the anchor loss.
The loss charged on an anchor never exceeds the escape of the chosen row. -/
theorem robust (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (ny : Y.card ≤ k + T + c)
    (cost : T + Z.card ≤ k) :
    ∃ G ∈ H, Disjoint G Z ∧ ∀ A ∈ H,
      8 * T + (if 0 < (G \ Y).card then 2 else 0) ≤ 6 * k + 3 * c + 3 * (Z \ Y).card +
        min (A \ (Y \ Z)).card (G \ Y).card + 8 * (G \ Y).card := by
  let K := {F | F ∈ H ∧ Disjoint F Z}
  have sub : K ⊆ H := fun _ h => h.1
  have ht : Resiste K (T - Z.card + 1) := residual hr le_rfl (by omega)
  obtain ⟨G, hg, bound⟩ := peak (K := K) (k := k) (fun F f => un F (sub f)) _ ht Y
  let w := (G \ Y).card
  have esc : ∀ F ∈ K, (F \ (Y \ Z)).card ≤ w := by
    intro F hf
    rw [after_veto Y hf.2]
    exact bound F hf
  have f := card_sdiff_add_card_inter Y Z
  have g := card_sdiff_add_card_inter Z Y
  rw [inter_comm Z Y] at g
  let N := k + T + c - (Y ∩ Z).card
  have nc : N + (Y ∩ Z).card = k + T + c := by unfold N; omega
  have sy : (Y \ Z).card ≤ N := by omega
  refine ⟨G, hg.1, hg.2, ?_⟩
  intro A ha
  let p := min (A \ (Y \ Z)).card w
  have pe : p ≤ w := min_le_right _ _
  have ext : ∃ D ∈ H, (D \ (Y \ Z)).card ≤ p := by
    rcases le_total (A \ (Y \ Z)).card w with l | r
    · exact ⟨A, ha, by unfold p; rw [min_eq_left l]⟩
    · exact ⟨G, hg.1, by unfold p; rw [min_eq_right r]; exact esc G hg⟩
  obtain ⟨D, hd, dp⟩ := ext
  change 8 * T + (if 0 < w then 2 else 0) ≤ 6 * k + 3 * c + 3 * (Z \ Y).card + p + 8 * w
  have ny' : (Y \ Z).card ≤ k + (T - Z.card) + (c + (Z \ Y).card) := by omega
  by_cases positive : 0 < w
  · have := mixed hp hr un sub ht (by omega) (by omega) esc ny' hd dp pe positive
    rw [ite_eq_left positive]
    omega
  · have := SharedTrace.price hp hr un margin sub ht (by omega) (by omega) esc ny'
    rw [ite_eq_right positive]
    omega

/-- Only vetoes of size at most k-T are needed for this restriction.
The loss vanishes when the veto misses the anchor and lies inside Y. -/
theorem resistant (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (ny : Y.card ≤ k + T + c)
    (ha : A ∈ H) (ay : A ⊆ Y) {r : ℕ} (cost : T + r ≤ k)
    (price : 6 * k + 3 * c + 3 * r < 8 * T) :
    Resiste {F | F ∈ H ∧ 8 * T + 2 ≤ 6 * k + 3 * c + 3 * r + 8 * (F \ Y).card}
      (r + 1) := by
  intro Z hz
  obtain ⟨G, hg, dis, all⟩ := robust hp hr un margin ny (Z := Z) (by omega)
  have incl : A \ (Y \ Z) ⊆ Z ∩ Y := by
    intro x h
    obtain ⟨xa, hx⟩ := mem_sdiff.mp h
    exact mem_inter.mpr ⟨by
      by_contra xz
      exact hx (mem_sdiff.mpr ⟨ay xa, xz⟩), ay xa⟩
  have count := card_le_card incl
  have card := card_sdiff_add_card_inter Z Y
  have bill := all A ha
  have pos : 0 < (G \ Y).card := by split at bill <;> omega
  rw [ite_eq_left pos] at bill
  exact ⟨G, ⟨hg, by omega⟩, dis⟩

/-- For a distant pair retain the third row from SharpPair.wide
and force a fourth row avoiding the original intersection. -/
theorem quartet (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (ha : A ∈ H) (hw : W ∈ H)
    (far : (A ∩ W).card + T ≤ k) :
    ∃ D ∈ H, ∃ C ∈ H, Disjoint D (A ∩ W) ∧
      6 * T ≤ k + 2 * (A ∪ W ∪ C).card + k % 2 ∧
      29 * T + 2 ≤ 6 * k + 9 * (A ∪ W ∪ D ∪ C).card + 3 * (k % 2) := by
  obtain ⟨C, hc, bound⟩ := SharpPair.wide hp hr un (by omega) (by omega) ha hw far
  let Y := A ∪ W ∪ C
  have aw := card_union_add_card_inter A W
  rw [un _ ha, un _ hw] at aw
  have acc := card_sdiff_add_card C (A ∪ W)
  rw [union_comm C] at acc
  have size : 6 * T ≤ k + 2 * Y.card + 1 := by unfold Y; omega
  have parity : 6 * T ≤ k + 2 * Y.card + k % 2 := by omega
  have len : k + T ≤ Y.card := by
    have := card_le_card (show A ∪ W ⊆ Y from subset_union_left)
    omega
  have inner : A ∩ W ⊆ Y := inter_subset_left.trans (subset_union_left.trans subset_union_left)
  obtain ⟨D, hd, miss, total⟩ := robust hp hr un margin
    (c := Y.card - (k + T)) (Y := Y) (Z := A ∩ W) (by omega) (by omega)
  have pay := total D hd
  rw [sdiff_eq_empty_iff_subset.mpr inner, card_empty] at pay
  have count := card_sdiff_add_card D Y
  rw [union_comm D Y] at count
  refine ⟨D, hd, C, hc, miss, parity, ?_⟩
  rw [union_right_comm (A ∪ W) D C]
  change 29 * T + 2 ≤ 6 * k + 9 * (Y ∪ D).card + 3 * (k % 2)
  split at pay <;> omega

/-- The exception transversal may have arbitrary location, with
no support-slack restriction beyond the single length condition. -/
theorem toll_full (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (margin : 3 * k + 2 ≤ 4 * T) (ny : Y.card ≤ k + T + c)
    (ha : A ∈ H) (ay : A ⊆ Y) (cost : T + Z.card ≤ k)
    (cover : ∀ F ∈ H, e < (F \ Y).card → ¬ Disjoint F Z) :
    8 * T ≤ 6 * k + 3 * c + 3 * (Z \ Y).card + min (A ∩ Z).card e + 8 * e := by
  obtain ⟨G, hg, dis, all⟩ := robust hp hr un margin ny cost
  have low := le_of_not_gt (fun h => cover G hg h dis)
  have incl : A \ (Y \ Z) ⊆ A ∩ Z := by
    intro x hx
    obtain ⟨a, nx⟩ := mem_sdiff.mp hx
    exact mem_inter.mpr ⟨a, by
      by_contra xz
      exact nx (mem_sdiff.mpr ⟨ay a, xz⟩)⟩
  have := card_le_card incl
  have bill := all A ha
  omega

/-- Direct implication of the quartet and the earlier pressure theorem.
This is not the strongest known result when 6T ≤ 5k+1. -/
theorem positive_minimum (hp : P7 H) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (margin : 3 * k + 2 ≤ 4 * T)
    {R : Lista α} (mn : Minima H R) (pos : 0 < (quad R).card) :
    47 * T + 9 * (quad R).card + 2 ≤ 42 * k + 3 * (k % 2) := by
  have tk := RankSharp.rank hp hr un
  have qsub : quad R ⊆ pago R := fun _ h => paga.mpr (.inl (es_quad.mp h))
  have card := card_le_card qsub
  have charge := cota hr un tk mn
  obtain ⟨A, ha, _⟩ := hr ∅ (by simp)
  obtain ⟨B, hb, far⟩ := Spreading.distant hr un tk ha
  obtain ⟨D, hd, C, hc, miss, _, low⟩ := quartet hp hr un margin ha hb far
  have empty := disjoint_iff_inter_eq_empty.mp miss.symm
  have high := NucleoMenor.amplitud hr un ha hb hd hc mn (by omega)
    (by rw [empty, empty_inter, card_empty]; exact pos)
  omega

/-- A direct detector for every internal veto, beyond the two references. -/
theorem at_thirty {m : ℕ} (large : 12 ≤ m) (hp : P7 H)
    (hr : Resiste H (23 * m - 1 + 1)) (un : ∀ F ∈ H, F.card = 30 * m)
    (ny : Y.card ≤ 54 * m) (zy : Z ⊆ Y) (cost : Z.card ≤ 7 * m + 1) :
    ∃ G ∈ H, Disjoint G Z ∧ m ≤ 9 * (G \ Y).card + 9 := by
  obtain ⟨G, hg, dis, all⟩ := robust hp hr un (by omega) (Y := Y) (Z := Z)
    (c := m + 1) (by omega) (by omega)
  have bill := all G hg
  rw [sdiff_eq_empty_iff_subset.mpr zy, card_empty] at bill
  exact ⟨G, hg, dis, by split at bill <;> omega⟩

#print axioms robust
#print axioms resistant
#print axioms quartet
#print axioms toll_full
#print axioms positive_minimum
#print axioms at_thirty
end ExteriorPressure
