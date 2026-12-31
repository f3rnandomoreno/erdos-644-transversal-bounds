import CommonExtension

/- A common region for arbitrarily many six-lists at once. The empty
sequence has V as its region. R9, Fernando Moreno Ruiz and OpenAI Codex. -/

open Finset Cobertura Seis Presion
namespace CoverWeights.Common

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V X Y A F S : Finset α} {k T n : ℕ} {M δ : ℚ} {ω : α → ℚ}
    {R : Lista α}

inductive Region (H : Set (Finset α)) (V : Finset α) : ℕ → Finset α → Prop
  | start : Region H V 0 V
  | step {n : ℕ} {S : Finset α} {R : Lista α} :
      Region H V n S → ZeroList H R → Region H V (n+1) (S ∩ triples R)

theorem Region.inside (D : Region H V n S) : S ⊆ V := by
  induction D with
  | start => exact Subset.refl V
  | step _ _ ih => exact inter_subset_left.trans ih

theorem Region.loss (D : Region H V n S) (C : Bill H V ω (2+δ)) :
    (∑ x ∈ V \ S, ω x) ≤ 3 * n * δ := by
  induction D with
  | start => simp
  | @step n S R _ z ih =>
    have eq : V \ (S ∩ triples R) = (V \ S) ∪ (V \ triples R) := by
      ext
      simp only [mem_sdiff,mem_inter,mem_union]
      tauto
    rw [eq, Nat.cast_add, Nat.cast_one]
    have pos := sum_nonneg (s := (V \ S) ∩ (V \ triples R)) (f := ω)
      (fun x hx => C.nonneg x (mem_sdiff.mp (mem_inter.mp hx).1).1)
    have pair : (∑ x ∈ (V \ S) ∪ (V \ triples R), ω x) +
        (∑ x ∈ (V \ S) ∩ (V \ triples R), ω x) =
        (∑ x ∈ V \ S, ω x) + (∑ x ∈ V \ triples R, ω x) := sum_union_inter
    linarith only [pos, pair, ih, z.loss C]

theorem Region.all_rows (D : Region H V n S) (C : Bill H V ω (2+δ))
    (hr : Resiste H (T + 1)) (un : ∀ F ∈ H, F.card = k) (tk : T ≤ k)
    (nd : 0 ≤ δ) (hf : F ∈ H) :
    (T : ℚ) ≤ (F ∩ S).card + k * ((3 * n + 1) * δ) := by
  have h := C.trace hr un tk nd (D.loss C) hf
  linarith only [h]

theorem Region.size (D : Region H V n S) (C : Bill H V ω (2+δ))
    (hr : Resiste H (T + 1)) (cheap : 3 * n * δ < 1) :
    (T : ℚ) * (2+δ-3*n*δ) ≤ S.card * (1+δ) := by
  have strong : 2+δ-3*n*δ ≤ ∑ x ∈ S, ω x := by
    have eq := sum_sdiff (f := ω) D.inside
    rw [C.total] at eq
    linarith only [D.loss C, eq]
  have size : T ≤ S.card := by
    by_contra! h
    obtain ⟨A,ha,miss⟩ := hr S (by omega)
    linarith only [cheap,strong,C.outside ha D.inside miss]
  obtain ⟨I, sub, count, best⟩ := heaviest (A := S) (B := T) ω size
  obtain ⟨A,ha,miss⟩ := hr I (by omega)
  have pay := C.outside ha (sub.trans D.inside) miss
  have wt := heaviest_remainder sub best
  rw [count] at wt
  have sn : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
  have top := mul_le_mul_of_nonneg_left strong (Nat.cast_nonneg T)
  linarith only [top, wt, mul_le_mul_of_nonneg_left pay sn,
    congrArg (fun y : ℚ => S.card * y) (sum_sdiff (f := ω) sub)]

#print axioms Region.loss
#print axioms Region.all_rows
#print axioms Region.size
end CoverWeights.Common
