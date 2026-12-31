import CommonTight

/- We charge the excess of a list in which one position can be a union.
The excess here counts d-3, without the extra d in the contact load.
R9, Fernando Moreno Ruiz and OpenAI Codex. -/

open Finset Cobertura Seis Presion
namespace CoverWeights.Common

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V X Y A F S : Finset α} {k T n : ℕ} {M δ : ℚ} {ω : α → ℚ}
    {R : Lista α}

def excess (R : Lista α) : ℕ := ∑ x ∈ base R, ((occ R x).card - 3)

structure Head (V X : Finset α) (ω : α → ℚ) (μ : ℚ) : Prop where
  inside : X ⊆ V
  nonneg : 0 ≤ μ
  upper : ∀ x ∈ V \ X, ω x ≤ μ
  lower : ∀ x ∈ X, μ ≤ ω x

variable {μ : ℚ}

theorem head_exists (C : Bill H V ω M) (h : n ≤ V.card) :
    ∃ X μ, X.card = n ∧ Head V X ω μ := by
  obtain ⟨X,xv,sz,best⟩ := heaviest (A := V) (B := n) ω h
  by_cases ne : (V \ X).Nonempty
  · obtain ⟨u,hu,top⟩ := exists_max_image (V \ X) ω ne
    exact ⟨X,ω u,sz,xv,C.nonneg u (mem_sdiff.mp hu).1,top,best u hu⟩
  · exact ⟨X,0,sz,xv,le_refl _,fun u hu => (ne ⟨u,hu⟩).elim,fun x hx => C.nonneg _ (xv hx)⟩

theorem Head.payment (D : Head V X ω μ) :
    X.card * μ ≤ ∑ x ∈ X, ω x := by
  simpa only [sum_const, nsmul_eq_mul] using
    sum_le_sum (s := X) (f := fun _ => μ) D.lower

theorem Head.budget (D : Head V X ω μ) (C : Bill H V ω M)
    (sub : ∀ i, R i ⊆ V \ X) :
    (∑ i : Idx, ∑ x ∈ R i, ω x) + 3 * (∑ x ∈ X, ω x) ≤
      3 * M + excess R * μ := by
  have br : base R ⊆ V \ X := by
    intro x hx
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
    exact sub i xi
  have inc (i : Idx) : (base R).filter (fun x => x ∈ R i) = R i := by
    ext x
    exact mem_filter.trans ⟨And.right, fun a => ⟨mem_biUnion.mpr ⟨i,mem_univ _,a⟩,a⟩⟩
  have eq : ∑ x ∈ base R, ((occ R x).card : ℚ) * ω x =
      ∑ i : Idx, ∑ x ∈ R i, ω x := by
    simp_rw [occ, card_filter, Nat.cast_sum, sum_mul]
    rw [sum_comm]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      ← sum_filter, inc]
  have upper (x : α) (hx : x ∈ base R) :
      ((occ R x).card : ℚ) * ω x ≤
        3 * ω x + (((occ R x).card - 3 : ℕ) : ℚ) * μ := by
    let d := (occ R x).card
    have le : (d : ℚ) ≤ 3 + ((d - 3 : ℕ) : ℚ) := by
      exact_mod_cast (show d ≤ 3 + (d - 3) by omega)
    have nn := C.nonneg x (mem_sdiff.mp (br hx)).1
    have pay := mul_le_mul_of_nonneg_left (D.upper x (br hx)) (Nat.cast_nonneg (d-3))
    change (d : ℚ) * ω x ≤ _
    linarith only [mul_le_mul_of_nonneg_right le nn, pay]
  have b := sum_le_sum upper
  rw [eq, sum_add_distrib, ← mul_sum, ← sum_mul, ← Nat.cast_sum] at b
  have v := C.increasing br sdiff_subset
  have e := sum_sdiff (f := ω) D.inside
  rw [C.total] at e
  unfold excess
  linarith only [v,e,b]

theorem Head.free (D : Head V X ω μ) (C : Bill H V ω M)
    (sub : ∀ i, R i ⊆ V \ X) (low : excess R ≤ 3 * X.card) :
    (∑ i : Idx, ∑ x ∈ R i, ω x) ≤ 3 * M := by
  have le : (excess R : ℚ) ≤ 3 * X.card := by exact_mod_cast low
  linarith only [D.budget C sub, D.payment, mul_le_mul_of_nonneg_right le D.nonneg]

#print axioms head_exists
#print axioms Head.budget
#print axioms Head.free
end CoverWeights.Common
