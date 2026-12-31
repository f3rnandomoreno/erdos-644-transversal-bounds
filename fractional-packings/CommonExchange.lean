import CommonLoad

/- Exchange through five common positions. A different choice of those
positions may be made at each step. R9, Fernando Moreno Ruiz and OpenAI Codex. -/

open Finset Cobertura Seis Presion
namespace CoverWeights.Common

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {V X Y A F S : Finset α} {k T n : ℕ} {M δ : ℚ} {ω : α → ℚ}
    {R : Lista α}

variable {μ : ℚ} {B G : Finset α}

def Link (H : Set (Finset α)) (X A B : Finset α) : Prop :=
  A ∈ H ∧ B ∈ H ∧ ∃ R : Lista α, ∃ i : Idx, R i = A ∪ B ∧
    (∀ j, j ≠ i → R j ∈ H) ∧ (∀ j, Disjoint (R j) X) ∧ excess R ≤ 3 * X.card

theorem Link.reverse (link : Link H X A B) : Link H X B A := by
  obtain ⟨ha,hb,R,i,both,rest,miss,cost⟩ := link
  exact ⟨hb,ha,R,i,both.trans (union_comm _ _),rest,miss,cost⟩

theorem Link.loss (link : Link H X A B) (C : Bill H V ω (2+δ)) (D : Head V X ω μ) :
    (∑ x ∈ A \ B, ω x) ≤ 3*δ := by
  obtain ⟨ha,hb,R,i,both,rest,miss,cost⟩ := link
  have sub (j : Idx) : R j ⊆ V \ X := by
    have incl : R j ⊆ V := by
      by_cases ji : j = i
      · rw [ji,both]
        exact union_subset (C.inside A ha) (C.inside B hb)
      · exact C.inside _ (rest j ji)
    exact fun _ hx => mem_sdiff.mpr ⟨incl hx, disjoint_left.mp (miss j) hx⟩
  have low := sum_le_sum (s := (univ.erase i)) (fun j hj =>
    C.covers (R j) (rest j (mem_erase.mp hj).1))
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), seis] at low
  norm_num at low
  have both' : R i = (A \ B) ∪ B := by rw [both]; ext; simp
  rw [both',sum_union sdiff_disjoint] at low
  linarith only [low, C.covers B hb, D.free C sub cost]

/-- At most n links. Isolated vertices remain in every ball around themselves. -/
inductive Reach (H : Set (Finset α)) (X : Finset α) : ℕ → Finset α → Finset α → Prop
  | start {n : ℕ} {A : Finset α} : A ∈ H → Reach H X n A A
  | step {n : ℕ} {A B G : Finset α} :
      Reach H X n A B → Link H X B G → Reach H X (n+1) A G

theorem Reach.loss (p : Reach H X n A B) (C : Bill H V ω (2+δ)) (D : Head V X ω μ)
    (nd : 0 ≤ δ) : (∑ x ∈ A \ B, ω x) ≤ 3*n*δ := by
  induction p with
  | @start n A ha =>
    simp only [sdiff_self]
    exact mul_nonneg (mul_nonneg (by decide) (Nat.cast_nonneg _)) nd
  | @step n A B G prev link ih =>
    have root : A ∈ H := by
      clear ih link
      induction prev with
      | start a => exact a
      | step _ _ h => exact h
    have u : A \ G ⊆ (A \ B) ∪ (B \ G) := by
      intro x hx
      simp only [mem_sdiff,mem_union] at *
      tauto
    have le := C.increasing u (union_subset (sdiff_subset.trans (C.inside _ root))
      (sdiff_subset.trans (C.inside _ link.1)))
    have pair : (∑ x ∈ (A \ B) ∪ (B \ G), ω x) =
        (∑ x ∈ A \ B, ω x) + (∑ x ∈ B \ G, ω x) :=
      sum_union (sdiff_disjoint.mono_right sdiff_subset)
    rw [pair] at le
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [le,ih,link.loss C D]

#print axioms Link.loss
#print axioms Reach.loss
end CoverWeights.Common
