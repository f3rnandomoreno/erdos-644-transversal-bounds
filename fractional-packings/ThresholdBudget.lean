import ChordBound

/- Fernando Moreno Ruiz, R9. OpenAI Codex. Keeping the mass lost to the
first veto and the mass left for a further escape in one inequality. -/

open Finset Cobertura
namespace CoverWeights.Chord

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V A L I F J G Z : Finset α} {k T w B : ℕ} {u μ s e : ℚ} {ω : α → ℚ}

set_option maxHeartbeats 1300000 in
theorem reserve_first (D : Frame H k T V ω A L μ w) (C : Fractional H V ω u)
    (un : ∀ F ∈ H, F.card = k) (hf : F ∈ H) (hg : G ∈ H)
    (il : I ⊆ L) (fi : Disjoint F I) :
    ((F \ (A ∪ L)).card : ℚ) * μ + (∑ x ∈ I, (ω x - μ)) +
      (∑ x ∈ G \ (A ∪ L ∪ F), ω x) ≤ k * μ - 1 + (u - T * μ) := by
  let Q := G \ (A ∪ L ∪ F)
  have both : (A ∪ F ∪ (L \ F)) = A ∪ L ∪ F := by
    ext x
    simp only [mem_union, mem_sdiff]
    tauto
  have dis : Disjoint (A ∪ F) (L \ F) :=
    disjoint_union_left.mpr ⟨D.separated.mono_right sdiff_subset, sdiff_disjoint.symm⟩
  have inc : A ∪ F ∪ (L \ F) ∪ Q ⊆ V := union_subset
    (union_subset (union_subset (C.inside A D.anchor) (C.inside F hf))
      (sdiff_subset.trans D.veto)) (sdiff_subset.trans (C.inside G hg))
  have split : Disjoint (A ∪ F ∪ (L \ F)) Q := by rw [both]; exact sdiff_disjoint.symm
  have top := mass_mono C inc (Subset.refl V)
  rw [sum_union split, sum_union dis, C.total] at top
  have exc := sum_le_sum_of_subset_of_nonneg (f := fun x => ω x - μ)
    (show I ⊆ L \ F from fun _ hi =>
      mem_sdiff.mpr ⟨il hi, fun xf => disjoint_left.mp fi xf hi⟩)
    (fun x hx _ => sub_nonneg.mpr (D.high x (mem_sdiff.mp hx).1))
  rw [sum_sub_distrib (s := L \ F), sum_const, nsmul_eq_mul] at exc
  have cap := mass_le (A := A ∩ F) (ω := ω) (μ := μ) (fun x hx =>
    D.low x (mem_sdiff.mpr ⟨C.inside F hf (mem_inter.mp hx).2,
      fun xl => disjoint_left.mp D.separated (mem_inter.mp hx).1 xl⟩))
  have eq : (∑ x ∈ A ∪ F, ω x) + (∑ x ∈ A ∩ F, ω x) =
      (∑ x ∈ A, ω x) + (∑ x ∈ F, ω x) := sum_union_inter
  rw [inter_comm A F] at cap eq
  have row := D.row_card (un F hf)
  have ls := card_sdiff_add_card_inter L F
  rw [inter_comm L F, D.count] at ls
  have len : (L \ F).card + k = T + (F ∩ A).card + (F \ (A ∪ L)).card := by omega
  have adj := congrArg (fun n : ℕ => (n : ℚ) * μ) len
  simp only [Nat.cast_add] at adj
  unfold Q at top
  linarith only [top, exc, cap, eq, adj, C.covers A D.anchor, C.covers F hf]

theorem reserve_second (D : Frame H k T V ω A L μ w) (C : Fractional H V ω u)
    (un : ∀ F ∈ H, F.card = k) (hg : G ∈ H) (gz : Disjoint G Z) (Y : Finset α) :
    ((G \ Y).card : ℚ) * μ ≤ k * μ - 1 + (∑ x ∈ L \ Z, (ω x - μ)) +
      (∑ x ∈ G \ Y, ω x) := by
  let U := G ∩ Y
  have low := mass_le (A := U \ L) (ω := ω) (μ := μ) (fun x hx =>
    D.low x (mem_sdiff.mpr ⟨C.inside G hg (mem_inter.mp (mem_sdiff.mp hx).1).1,
      (mem_sdiff.mp hx).2⟩))
  have exc := sum_le_sum_of_subset_of_nonneg (f := fun x => ω x - μ)
    (show U ∩ L ⊆ L \ Z from fun _ hx =>
      mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
        fun z => disjoint_left.mp gz (mem_inter.mp (mem_inter.mp hx).1).1 z⟩)
    (fun x hx _ => sub_nonneg.mpr (D.high x (mem_sdiff.mp hx).1))
  rw [sum_sub_distrib (s := U ∩ L), sum_const, nsmul_eq_mul] at exc
  have eq := sum_sdiff (f := ω) (show U ∩ L ⊆ U from inter_subset_left ..)
  rw [sdiff_inter_self_left] at eq
  have eq' := sum_sdiff (f := ω) (show G ∩ Y ⊆ G from inter_subset_left ..)
  rw [sdiff_inter_self_left] at eq'
  have len : (U \ L).card + (U ∩ L).card + (G \ Y).card = k := by
    rw [card_sdiff_add_card_inter, card_inter_add_card_sdiff, un G hg]
  have adj := congrArg (fun n : ℕ => (n : ℚ) * μ) len
  simp only [Nat.cast_add] at adj
  unfold U at adj eq exc low
  linarith only [low, exc, eq, eq', adj, C.covers G hg]

/-- The excess left after a veto of Z is controlled by the excess consumed by I. -/
theorem trim {d : α → ℚ} (pl : 0 < L.card)
    (il : I ⊆ L) (zl : Z ⊆ L)
    (hi : ∀ x ∈ L \ I, ∀ y ∈ I, d x ≤ d y)
    (hz : ∀ x ∈ L \ Z, ∀ y ∈ Z, d x ≤ d y)
    (nn : ∀ x ∈ L, 0 ≤ d x)
    (sizes : 4 * L.card ≤ 4 * Z.card + 9 * I.card) :
    4 * (∑ x ∈ L \ Z, d x) ≤ 9 * (∑ x ∈ I, d x) := by
  have one := heaviest_remainder il hi
  have two := heaviest_remainder zl hz
  have eq := congrArg (fun v => (L.card : ℚ) * v) (sum_sdiff (f := d) il)
  have size : 4 * (L.card : ℚ) ≤ 4 * Z.card + 9 * I.card := by exact_mod_cast sizes
  have c := mul_le_mul_of_nonneg_right size (sum_nonneg nn)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pl : (0 : ℚ) < L.card)
  linarith only [one, two, c, eq]

#print axioms trim
#print axioms reserve_first
#print axioms reserve_second
end CoverWeights.Chord
