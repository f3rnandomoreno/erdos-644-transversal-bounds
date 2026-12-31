import Pressure

/-!
The elementary rank bound and the exact six-list minimum for the complete
family from Section 7 of the anchored almost-cores paper. Research directed
by Fernando Moreno Ruiz. The existing proof of P7 for the complete family
is Erdos644.complete_P7 in Erdos644/IgualdadP7.lean. The earlier paper credits
Codex for the example and its elementary proof. The cores-lean README credits
Claude Code agents using Opus 5.5 for the previous Lean proofs. This file
does not import that package. The bridge takes its statement as an input.
-/
namespace RankSharp
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)} {k T m : ℕ}
    {A B V : Finset α} {R : Lista α}

private theorem halves (ha : A.card = k) :
    ∃ U W : Finset α, (∀ x ∈ A, x ∈ U ∨ x ∈ W) ∧
      2 * U.card ≤ k + 1 ∧ 2 * W.card ≤ k + 1 := by
  obtain ⟨U, ua, cu⟩ := exists_subset_card_eq (s := A) (n := k / 2) (by omega)
  refine ⟨U, A \ U, ?_, by omega, ?_⟩
  · intro x hx
    by_cases h : x ∈ U
    · exact .inl h
    · exact .inr (mem_sdiff.mpr ⟨hx, h⟩)
  · rw [card_sdiff_of_subset ua]
    omega

private theorem misses {U W C : Finset α} {x y : α}
    (d : Disjoint C (U ∪ W)) (xu : x ∈ U) (yw : y ∈ W) (hit : x ∈ C ∨ y ∈ C) :
    False := by
  rcases hit with h | h
  · exact disjoint_left.mp d h (mem_union_left _ xu)
  · exact disjoint_left.mp d h (mem_union_right _ yw)

/-- With T > k one can veto any pair of halves of two disjoint rows.
Four replies and the two rows already rule out a hitting pair. -/
theorem rank (hp : P7 H) (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k) :
    T ≤ k := by
  by_contra! tk
  obtain ⟨A, ha, _⟩ := hr ∅ (by simp)
  have ka := un _ ha
  obtain ⟨B, hb, ba⟩ := hr A (by omega)
  obtain ⟨U, W, splitA, u, w⟩ := halves ka
  obtain ⟨I, J, splitB, i, j⟩ := halves (un _ hb)
  obtain ⟨C, hc, dc⟩ := hr (U ∪ I) (by have := card_union_le U I; omega)
  obtain ⟨D, hd, dd⟩ := hr (U ∪ J) (by have := card_union_le U J; omega)
  obtain ⟨E, he, de⟩ := hr (W ∪ I) (by have := card_union_le W I; omega)
  obtain ⟨G, hg, dg⟩ := hr (W ∪ J) (by have := card_union_le W J; omega)
  let L : Finset (Finset α) := {A, B, C, D, E, G}
  have sub : (L : Set (Finset α)) ⊆ H := by
    intro F hf
    simp only [L, mem_coe, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have count : L.card ≤ 7 := by
    unfold L
    have := card_insert_le A {B, C, D, E, G}
    have := card_insert_le B {C, D, E, G}
    have := card_insert_le C {D, E, G}
    have := card_insert_le D {E, G}
    have := card_insert_le E {G}
    have := card_singleton G
    omega
  have no {x y : α} (xa : x ∈ A) (yb : y ∈ B)
      (hit : ∀ F ∈ L, x ∈ F ∨ y ∈ F) : False := by
    rcases splitA x xa with xu | xw <;> rcases splitB y yb with yi | yj
    · exact misses dc xu yi (hit C (by simp [L]))
    · exact misses dd xu yj (hit D (by simp [L]))
    · exact misses de xw yi (hit E (by simp [L]))
    · exact misses dg xw yj (hit G (by simp [L]))
  obtain ⟨x, y, hit⟩ := hp L sub count
  rcases hit A (by simp [L]) with xa | ya
  · have yb := (hit B (by simp [L])).resolve_left (fun xb => disjoint_left.mp ba xb xa)
    exact no xa yb hit
  · have xb := (hit B (by simp [L])).resolve_right (fun yb => disjoint_left.mp ba yb ya)
    exact no ya xb (fun F hf => (hit F hf).symm)

#print axioms rank

/-- The support of an admissible six-list pays three incidences per
point, plus one extra for each point of degree four. -/
theorem capacity (inside : ∀ F ∈ H, F ⊆ V) (un : ∀ F ∈ H, F.card = k)
    (ok : Corta H R) : 6 * k ≤ 3 * V.card + (quad R).card := by
  have sub : base R ⊆ V := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact inside _ (ok.1 i) hi
  have all := incidencias (R := R) (fun i => un _ (ok.1 i)) univ
  rw [seis] at all
  simp only [univ_inter] at all
  have point (x : α) : (occ R x).card ≤ 3 + if (occ R x).card = 4 then 1 else 0 := by
    have := ok.2 x
    split <;> omega
  have tot := sum_le_sum (s := base R) (fun x _ => point x)
  rw [all, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ← card_filter] at tot
  change 6 * k ≤ (base R).card * 3 + (quad R).card at tot
  have := card_le_card sub
  omega

/-- All (4m+1)-subsets of V. -/
def complete (V : Finset α) (m : ℕ) : Set (Finset α) :=
  {F | F ⊆ V ∧ F.card = 4 * m + 1}

theorem resistance (n : V.card = 7 * m + 2) :
    Resiste (complete V m) (3 * m + 1 + 1) := by
  intro Z hz
  have cnt := card_sdiff_add_card_inter V Z
  have iz := card_le_card (show V ∩ Z ⊆ Z from inter_subset_right)
  obtain ⟨F, f, cf⟩ := exists_subset_card_eq (s := V \ Z) (n := 4 * m + 1) (by omega)
  exact ⟨F, ⟨f.trans sdiff_subset, cf⟩, sdiff_disjoint.mono_left f⟩

/-- Interface to the earlier finite-transversal formulation of P7.
For V = univ on Fin (7*m+2), the input is exactly the unfolded statement
of Erdos644.complete_P7 for positive m. The empty transversal case uses
a default point supplied by V. -/
theorem of_complete_P7 (n : V.card = 7 * m + 2)
    (old : ∀ S ⊆ V.powersetCard (4 * m + 1), S.card ≤ 7 →
      ∃ X : Finset α, X.card ≤ 2 ∧ ∀ E ∈ S, ∃ x ∈ X, x ∈ E) :
    P7 (complete V m) := by
  intro L sub size
  have incl : L ⊆ V.powersetCard (4 * m + 1) :=
    fun _ h => mem_powersetCard.mpr (sub h)
  obtain ⟨X, cx, hit⟩ := old L incl size
  obtain ⟨v, _⟩ := card_pos.mp (show 0 < V.card by omega)
  have ex : ∃ x y : α, ∀ z ∈ X, z = x ∨ z = y := by
    by_cases h : X.Nonempty
    · obtain ⟨x, hx⟩ := h
      by_cases g : (X.erase x).Nonempty
      · obtain ⟨y, hy⟩ := g
        have eq := card_erase_add_one hx
        have other := card_erase_add_one hy
        refine ⟨x, y, ?_⟩
        intro z hz
        by_contra! no
        have p := card_pos.mpr (show ((X.erase x).erase y).Nonempty from
          ⟨z, mem_erase.mpr ⟨no.2, mem_erase.mpr ⟨no.1, hz⟩⟩⟩)
        omega
      exact ⟨x, x, fun z hz => .inl (by
        by_contra ne
        exact g ⟨z, mem_erase.mpr ⟨ne, hz⟩⟩)⟩
    exact ⟨v, v, fun z hz => (h ⟨z, hz⟩).elim⟩
  obtain ⟨x, y, xy⟩ := ex
  refine ⟨x, y, ?_⟩
  intro E he
  obtain ⟨z, hz, ze⟩ := hit E he
  rcases xy z hz with rfl | rfl
  · exact .inl ze
  · exact .inr ze

/-- One step further there is a blocking set. This fixes the
transversal number at 3m+2, even if the ambient type is larger. -/
theorem blocking (n : V.card = 7 * m + 2) :
    ¬ Resiste (complete V m) (3 * m + 2 + 1) := by
  intro hr
  obtain ⟨Z, z, cz⟩ := exists_subset_card_eq (s := V) (n := 3 * m + 2) (by omega)
  obtain ⟨F, ⟨fv, cf⟩, d⟩ := hr Z (by omega)
  have size := card_le_card (union_subset fv z)
  rw [card_union_of_disjoint d] at size
  omega

theorem minimum_exists (n : V.card = 7 * m + 2) :
    ∃ R : Lista α, Minima (complete V m) R :=
  Seis.existe (resistance n) (k := 4 * m + 1) (fun _ h => h.2) (by omega)

/-- Exact q in the complete example. The incidence lower bound applies
to every admissible list. The pressure upper bound needs minimality. -/
theorem minimum_value (n : V.card = 7 * m + 2) (mn : Minima (complete V m) R) :
    (quad R).card = 3 * m ∧
      7 * (3 * m + 1) + (quad R).card = 6 * (4 * m + 1) + 1 := by
  have un : ∀ F ∈ complete V m, F.card = 4 * m + 1 := fun _ h => h.2
  have lo := capacity (H := complete V m) (V := V) (fun _ h => h.1) un mn.1
  have hi := Seis.cota (resistance n) un (by omega) mn
  have sub : quad R ⊆ pago R := fun _ h => paga.mpr (.inl (es_quad.mp h))
  have := card_le_card sub
  omega

theorem sharp (n : V.card = 7 * m + 2) :
    Resiste (complete V m) (3 * m + 1 + 1) ∧
    (∃ R : Lista α, Minima (complete V m) R) ∧
    ∀ R : Lista α, Minima (complete V m) R →
      (quad R).card = 3 * m ∧
      7 * (3 * m + 1) + (quad R).card = 6 * (4 * m + 1) + 1 :=
  ⟨resistance n, minimum_exists n, fun _ mn => minimum_value n mn⟩

/-- The example is in both ranges and simultaneously attains the
additive constants in the sevenfold and sixty-sixfold estimates. -/
theorem sharp_both (n : V.card = 7 * m + 2) (hm : 1 ≤ m)
    (mn : Minima (complete V m) R) :
    0 < (quad R).card ∧
    3 * (4 * m + 1) ≤ 4 * (3 * m + 1) ∧ 3 * m + 1 ≤ 4 * m + 1 ∧
    5 * (3 * m + 1) ≤ 4 * (4 * m + 1) + 2 ∧
    6 * (3 * m + 1) ≤ 5 * (4 * m + 1) + 1 ∧
    7 * (3 * m + 1) + (quad R).card = 6 * (4 * m + 1) + 1 ∧
    66 * (3 * m + 1) + 10 * (quad R).card = 57 * (4 * m + 1) + 9 := by
  have := minimum_value n mn
  omega

#print axioms capacity
#print axioms of_complete_P7
#print axioms blocking
#print axioms sharp
#print axioms sharp_both

end RankSharp
