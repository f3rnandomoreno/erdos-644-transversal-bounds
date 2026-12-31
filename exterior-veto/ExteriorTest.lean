import StrictTriple

/-!
Two budgets in the seven-row test. Preliminary replies belong to K and
cost t, while the four replies after an empty triple use H and cost T.
The three-colour strictness input is StrictTriple.interior, from the
confinement paper. The set-filling argument adapts its pair-gap method.
Research directed by Fernando Moreno Ruiz.
-/
open Finset Cobertura
namespace ExteriorPressure
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
    {A W G Y : Finset α} {T t k e p n a b : ℕ}

/-- Veto C first. Spend the remaining budget outside J within Y. -/
theorem fill (ht : Resiste K (t + 1)) (esc : ∀ F ∈ K, (F \ Y).card ≤ e)
    (J C : Finset α) (cost : C.card ≤ t) :
    ∃ F ∈ K, Disjoint F C ∧ ((J ∪ F).card ≤ J.card + e ∨
      (J ∪ F).card + t ≤ (J ∪ Y).card + e + C.card) := by
  obtain ⟨Z, sub, cz⟩ := exists_subset_card_eq
    (s := Y \ J) (n := min (Y \ J).card (t - C.card)) (min_le_left _ _)
  have := card_union_le C Z
  obtain ⟨F, hf, miss⟩ := ht (C ∪ Z) (by omega)
  obtain ⟨fc, fz⟩ := disjoint_union_right.mp miss
  have d : Disjoint (J ∪ F) Z :=
    disjoint_union_left.mpr ⟨sdiff_disjoint.symm.mono_right sub, fz⟩
  have incl : J ∪ F ∪ Z ⊆ J ∪ Y ∪ (F \ Y) := by
    intro x hx
    rcases mem_union.mp hx with g | z
    · rcases mem_union.mp g with j | f
      · exact mem_union_left _ (mem_union_left _ j)
      by_cases y : x ∈ Y
      · exact mem_union_left _ (mem_union_right _ y)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨f, y⟩)
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mp (sub z)).1)
  have h := (card_le_card incl).trans (card_union_le _ _)
  rw [card_union_of_disjoint d] at h
  have size := card_sdiff_add_card Y J
  rw [union_comm Y J] at size
  have := esc F hf
  exact ⟨F, hf, fc, by omega⟩

theorem joined (ny : Y.card ≤ n) (ap : (A \ Y).card ≤ p) :
    (A ∪ Y).card ≤ n + p := by
  have := card_sdiff_add_card A Y
  omega

theorem joined_two (ny : Y.card ≤ n) (ap : (A \ Y).card ≤ p) (we : (W \ Y).card ≤ e) :
    (A ∪ W ∪ Y).card ≤ n + p + e := by
  rw [Nat.add_assoc]
  apply joined ny
  rw [union_sdiff_distrib]
  exact (card_union_le _ _).trans (Nat.add_le_add ap we)

/-- An overlap at most the cutoff must be small. Of the three test
rows only G and the third row must be in the restricted family. -/
theorem gap (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k)
    (sub : K ⊆ H) (ht : Resiste K (t + 1)) (esc : ∀ F ∈ K, (F \ Y).card ≤ e)
    (ny : Y.card ≤ n) (ha : A ∈ H) (ap : (A \ Y).card ≤ p) (hg : G ∈ K)
    (cost : (A ∩ G).card ≤ t) (inner : k + (A ∩ G).card < 2 * T)
    (cut : n + p + 2 * e + (A ∩ G).card ≤ 2 * T + t) :
    2 * T + (A ∩ G).card ≤ 2 * k + e := by
  by_contra! h
  obtain ⟨F, hf, dis, cap⟩ := fill ht esc (A ∪ G) (A ∩ G) cost
  have wide := StrictTriple.interior hp hr un ha (sub hg) (sub hf) dis (by omega) inner
  have j := joined_two ny ap (esc G hg)
  have eq := card_union_add_card_inter A G
  rw [un _ ha, un _ (sub hg)] at eq
  omega

/-- A single block selects the first auxiliary row. -/
theorem one (ht : Resiste K (t + 1)) (un : ∀ F ∈ K, F.card = k)
    (esc : ∀ F ∈ K, (F \ Y).card ≤ e) (ny : Y.card ≤ n)
    {l : ℕ} (ka : A.card = l) (ap : (A \ Y).card ≤ p) (room : a ≤ l) (cost : l ≤ t + a) :
    ∃ W ∈ K, (A ∩ W).card ≤ a ∧
      (k ≤ e + (A ∩ W).card ∨ k + t + a ≤ n + p + e + (A ∩ W).card) := by
  obtain ⟨C, ca, cc⟩ := exists_subset_card_eq (s := A) (n := l - a) (by omega)
  obtain ⟨W, hw, wc, cap⟩ := fill ht esc A C (by omega)
  have incl : A ∩ W ⊆ A \ C :=
    fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp h).1, disjoint_left.mp wc (mem_inter.mp h).2⟩
  have le := card_le_card incl
  rw [card_sdiff_of_subset ca] at le
  have j := joined ny ap
  have eq := card_union_add_card_inter A W
  rw [un _ hw] at eq
  exact ⟨W, hw, by omega⟩

/-- Keep two blocks of possibly unequal sizes, accounting for the exterior
of each row. Filling the rest of the veto gives a lower bound on the sum
of the two observed contacts. -/
theorem two (ht : Resiste K (t + 1)) (un : ∀ F ∈ K, F.card = k)
    (esc : ∀ F ∈ K, (F \ Y).card ≤ e) (ny : Y.card ≤ n)
    {l : ℕ} (ka : A.card = l) (ap : (A \ Y).card ≤ p) (hw : W ∈ K)
    (left : a + (A ∩ W).card ≤ l) (right : b + (A ∩ W).card ≤ k)
    (cost : l + k ≤ t + (A ∩ W).card + a + b) :
    ∃ G ∈ K, (A ∩ G).card ≤ a ∧ (W ∩ G).card ≤ b ∧
      (k ≤ e + (A ∩ G).card + (W ∩ G).card ∨
       k + t + a + b ≤ n + p + 2 * e + (A ∩ G).card + (W ∩ G).card) := by
  have kw := un _ hw
  have ja := card_sdiff_add_card_inter A W
  have jw := card_sdiff_add_card_inter W A
  rw [inter_comm W A] at jw
  obtain ⟨S, sa, cs⟩ := exists_subset_card_eq (s := A \ W) (n := a) (by omega)
  obtain ⟨R, rw', cr⟩ := exists_subset_card_eq (s := W \ A) (n := b) (by omega)
  have sw : Disjoint S W := sdiff_disjoint.mono_left sa
  have ra : Disjoint R A := sdiff_disjoint.mono_left rw'
  have sr : Disjoint S R := sw.mono_right (rw'.trans sdiff_subset)
  have incl := union_subset_union (show S ⊆ A from sa.trans sdiff_subset)
    (show R ⊆ W from rw'.trans sdiff_subset)
  have count := card_sdiff_add_card_eq_card incl
  rw [card_union_of_disjoint sr] at count
  have u := card_union_add_card_inter A W
  obtain ⟨G, hg, gc, cap⟩ := fill ht esc (A ∪ W) ((A ∪ W) \ (S ∪ R)) (by omega)
  have hits (x : α) (xg : x ∈ G) (xj : x ∈ A ∪ W) : x ∈ S ∪ R := by
    by_contra h
    exact disjoint_left.mp gc xg (mem_sdiff.mpr ⟨xj, h⟩)
  have ag : A ∩ G ⊆ S := by
    intro x h
    obtain ⟨xa, xg⟩ := mem_inter.mp h
    exact (mem_union.mp (hits x xg (mem_union_left _ xa))).resolve_right
      (fun xr => disjoint_left.mp ra xr xa)
  have wg : W ∩ G ⊆ R := by
    intro x h
    obtain ⟨xw, xg⟩ := mem_inter.mp h
    exact (mem_union.mp (hits x xg (mem_union_right _ xw))).resolve_left
      (fun xs => disjoint_left.mp sw xs xw)
  have size := card_union_add_card_inter (A ∪ W) G
  rw [union_inter_distrib_right, un _ hg] at size
  have j := joined_two ny ap (esc W hw)
  have := card_union_le (A ∩ G) (W ∩ G)
  exact ⟨G, hg, (card_le_card ag).trans cs.le, (card_le_card wg).trans cr.le, by omega⟩

#print axioms gap
#print axioms one
#print axioms two
end ExteriorPressure
