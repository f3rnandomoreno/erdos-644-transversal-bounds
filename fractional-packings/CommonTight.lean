import CommonIntersection

/- A single support works with every six-list, including lists not used
to choose the cover. R9, Fernando Moreno Ruiz and OpenAI Codex. -/

open Finset Cobertura Seis Presion
namespace CoverWeights.Common

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V X Y A F S : Finset α} {k T n : ℕ} {M δ : ℚ} {ω : α → ℚ}
    {R : Lista α}

def support (V : Finset α) (ω : α → ℚ) := V.filter (fun x => 0 < ω x)

theorem triple_count (un : ∀ F ∈ H, F.card = k) (z : ZeroList H R) :
    (triples R).card ≤ 2*k := by
  have eq := incidencias (R := R) (k := k) (fun i => un _ (z.1 i)) univ
  simp only [univ_inter, seis] at eq
  have sub : triples R ⊆ base R := filter_subset _ _
  have cost := sum_le_sum_of_subset sub (f := fun x => (occ R x).card)
  have ex : ∑ x ∈ triples R, (occ R x).card = ∑ _x ∈ triples R, 3 :=
    sum_congr rfl (fun x hx => es_triple.mp hx)
  rw [ex, sum_const, nsmul_eq_mul, Nat.cast_id] at cost
  omega

theorem Bill.vanish (C : Bill H V ω M) :
    (∑ x ∈ V \ support V ω, ω x) = 0 := by
  apply sum_eq_zero
  intro x hx
  obtain ⟨xv, no⟩ := mem_sdiff.mp hx
  exact le_antisymm (le_of_not_gt (fun h => no (mem_filter.mpr ⟨xv,h⟩))) (C.nonneg x xv)

theorem Bill.saturated (C : Bill H V ω 2) (z : ZeroList H R) :
    support V ω ⊆ triples R ∧ ∀ i, (∑ x ∈ R i, ω x) = 1 := by
  have B : Bill H V ω (2+0) := by simpa using C
  have pos := sum_nonneg (s := V \ triples R) (f := ω)
    (fun x hx => C.nonneg x (mem_sdiff.mp hx).1)
  constructor
  · intro x hx
    by_contra no
    obtain ⟨a,b⟩ := mem_filter.mp hx
    have le := C.increasing (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨a,no⟩ :
      x ∈ V \ triples R)) sdiff_subset
    rw [sum_singleton] at le
    linarith only [b, le, z.loss B]
  · intro i
    linarith only [C.covers _ (z.1 i), z.row B i, pos]

theorem Bill.contact (C : Bill H V ω 2) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (tk : T ≤ k) (hf : F ∈ H) :
    T ≤ (F ∩ support V ω).card := by
  have B : Bill H V ω (2+0) := by simpa using C
  have h := B.trace hr un tk (le_refl 0) C.vanish.le hf
  simpa using h

theorem Bill.other (C : Bill H V ω 2) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (tk : T ≤ k) (z : ZeroList H R) (i : Idx) :
    T ≤ (support V ω \ R i).card := by
  have sv : support V ω ⊆ V := filter_subset _ _
  have eq := sum_sdiff (f := ω) sv
  rw [C.vanish, C.total, zero_add] at eq
  have remove := sum_sdiff (f := ω) (show support V ω ∩ R i ⊆ support V ω
    from inter_subset_left)
  rw [sdiff_inter_self_left] at remove
  have cap := C.increasing (show support V ω ∩ R i ⊆ R i from inter_subset_right)
    (C.inside _ (z.1 i))
  have a : 2 - 1 - (∑ x ∈ support V ω \ R i, ω x) ≤ 0 := by
    linarith only [cap, eq, remove, (C.saturated z).2 i]
  simpa using C.cost hr un tk (sdiff_subset.trans sv) (le_refl 0) a

theorem Bill.common_size (C : Bill H V ω 2) (hr : Resiste H (T + 1))
    (un : ∀ F ∈ H, F.card = k) (tk : T ≤ k) (z : ZeroList H R) :
    2*T ≤ (support V ω).card ∧ (support V ω).card ≤ 2*k := by
  have a := C.contact hr un tk (z.1 0)
  rw [inter_comm] at a
  have b := C.other hr un tk z 0
  have := card_inter_add_card_sdiff (support V ω) (R 0)
  exact ⟨by omega, (card_le_card (C.saturated z).1).trans (triple_count un z)⟩

#print axioms triple_count
#print axioms Bill.saturated
#print axioms Bill.contact
#print axioms Bill.other
#print axioms Bill.common_size
end CoverWeights.Common
