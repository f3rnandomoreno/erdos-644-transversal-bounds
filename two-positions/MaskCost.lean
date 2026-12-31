import MaskParity

/-!
Sharp lower threshold for six fixed vetoes covering X × (X ∪ Y).
The argument uses the equality case of a rectangular incidence count
and the parity obstruction in MaskParity.divisible.
Research directed by Fernando Moreno Ruiz.
-/
namespace MaskParity
open Finset Seis
variable {α : Type*} [DecidableEq α] {X Y : Finset α}
    {V : Lista α} {B m : ℕ}

def Cross (X Y : Finset α) (V : Lista α) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X ∪ Y, ∃ t, x ∈ V t ∧ y ∈ V t

private theorem coincide {ι : Type*} {S : Finset ι} {f g : ι → ℕ}
    (le : ∀ i ∈ S, f i ≤ g i) (rev : ∑ i ∈ S, g i ≤ ∑ i ∈ S, f i) :
    ∀ i ∈ S, f i = g i := by
  intro i hi
  by_contra h
  have strict : f i < g i := lt_of_le_of_ne (le i hi) h
  exact (not_lt_of_ge rev) (sum_lt_sum le ⟨i, hi, strict⟩)

private theorem fiber_sum (X : Finset α) (V : Lista α) :
    (∑ x ∈ X, (occ V x).card) = ∑ i, (fiber X V i).card := by
  unfold occ
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  congr 1

private theorem budget (sep : Disjoint X Y) (cost : ∀ i, (V i).card ≤ B) (i : Idx) :
    (fiber X V i).card + (fiber Y V i).card ≤ B := by
  have d : Disjoint (fiber X V i) (fiber Y V i) :=
    sep.mono inter_subset_left inter_subset_left
  rw [← card_union_of_disjoint d]
  exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (cost i)

private theorem mask_capacity {x : α} (cost : ∀ i, (V i).card ≤ B)
    (reach : ∀ y ∈ X, ∃ i, x ∈ V i ∧ y ∈ V i) :
    X.card ≤ (occ V x).card * B := by
  have sub : X ⊆ (occ V x).biUnion V := by
    intro y hy
    obtain ⟨i, xi, yi⟩ := reach y hy
    exact mem_biUnion.mpr ⟨i, mem_occ.mpr xi, yi⟩
  have h := sum_le_card_nsmul (occ V x) (fun i => (V i).card) B (fun i _ => cost i)
  rw [Nat.nsmul_eq_mul] at h
  exact ((card_le_card sub).trans card_biUnion_le).trans h

/-- At or below the putative half-integral price all masks are tight. -/
theorem mask_sizes (pos : 0 < m) (nx : X.card = 9 * m) (ny : Y.card = 9 * m)
    (sep : Disjoint X Y) (cost : ∀ i, (V i).card ≤ B) (cross : Cross X Y V)
    (low : 2 * B ≤ 15 * m) :
    2 * B = 15 * m ∧ (∀ x ∈ X, (occ V x).card = 3) ∧
      (∀ y ∈ Y, (occ V y).card = 2) ∧ (∑ i, (fiber X V i).card) = 27 * m := by
  have left (x : α) (hx : x ∈ X) : 3 ≤ (occ V x).card := by
    have cap := mask_capacity cost (cross x hx)
    rw [card_union_of_disjoint sep] at cap
    by_contra! bad
    have := cap.trans (Nat.mul_le_mul_right _ (show (occ V x).card ≤ 2 by omega))
    omega
  have right (y : α) (hy : y ∈ Y) : 2 ≤ (occ V y).card := by
    have reach (x : α) (hx : x ∈ X) : ∃ i, y ∈ V i ∧ x ∈ V i := by
      obtain ⟨i, xi, yi⟩ := cross x hx y (mem_union_right _ hy)
      exact ⟨i, yi, xi⟩
    have cap := mask_capacity cost reach
    by_contra! bad
    have := cap.trans (Nat.mul_le_mul_right _ (show (occ V y).card ≤ 1 by omega))
    omega
  have l := sum_le_sum left
  have r := sum_le_sum right
  have total := sum_le_sum (s := univ) (fun i _ => budget sep cost i)
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, seis] at total
  rw [sum_const, Nat.nsmul_eq_mul, nx, fiber_sum] at l
  rw [sum_const, Nat.nsmul_eq_mul, ny, fiber_sum] at r
  refine ⟨by omega, ?_, ?_, by omega⟩
  · have eq := coincide (f := fun _ => 3) left
      (by rw [sum_const, Nat.nsmul_eq_mul, nx, fiber_sum]; omega)
    exact fun x hx => (eq x hx).symm
  · have eq := coincide (f := fun _ => 2) right
      (by rw [sum_const, Nat.nsmul_eq_mul, ny, fiber_sum]; omega)
    exact fun y hy => (eq y hy).symm

#print axioms mask_sizes

private theorem area_lower (cross : Cross X Y V) :
    X.card * Y.card ≤ ∑ i, (fiber X V i).card * (fiber Y V i).card := by
  let rect := fun i => fiber X V i ×ˢ fiber Y V i
  have sub : X ×ˢ Y ⊆ univ.biUnion rect := by
    rintro ⟨x, y⟩ h
    obtain ⟨hx, hy⟩ := mem_product.mp h
    obtain ⟨i, xi, yi⟩ := cross x hx y (mem_union_right _ hy)
    exact mem_biUnion.mpr ⟨i, mem_univ i,
      mem_product.mpr ⟨mem_inter.mpr ⟨hx, xi⟩, mem_inter.mpr ⟨hy, yi⟩⟩⟩
  have h := (card_le_card sub).trans card_biUnion_le
  simpa only [rect, card_product] using h

/-- The gap in one rectangle is at least the square of 2a - 9m. -/
private theorem price {a b : ℕ} (cap : 2 * (a + b) ≤ 15 * m) :
    4 * (a * b) + 6 * m * a ≤ 81 * m * m ∧
    (4 * (a * b) + 6 * m * a = 81 * m * m → 2 * a = 9 * m) := by
  have h := Nat.mul_le_mul_left (2 * a) cap
  constructor
  · nlinarith only [h, sq_nonneg (2 * (a : ℤ) - 9 * m)]
  intro eq
  by_contra bad
  have ne : 2 * (a : ℤ) - 9 * m ≠ 0 := by omega
  nlinarith only [h, eq, sq_pos_of_ne_zero ne]

/-- Every X-fiber is balanced at the threshold. -/
theorem balanced_fibers (nx : X.card = 9 * m) (ny : Y.card = 9 * m)
    (sep : Disjoint X Y) (cost : ∀ i, (V i).card ≤ B) (cross : Cross X Y V)
    (low : 2 * B ≤ 15 * m) (mass : (∑ i, (fiber X V i).card) = 27 * m) :
    ∀ i, 2 * (fiber X V i).card = X.card := by
  have rule (i : Idx) := price (a := (fiber X V i).card) (b := (fiber Y V i).card)
    (m := m) (by have := budget sep cost i; omega)
  have lower := area_lower cross
  rw [nx, ny] at lower
  have rev : (∑ _i : Idx, 81 * m * m) ≤
      ∑ i : Idx, (4 * ((fiber X V i).card * (fiber Y V i).card) +
        6 * m * (fiber X V i).card) := by
    rw [sum_const, Nat.nsmul_eq_mul, seis, sum_add_distrib, ← mul_sum, ← mul_sum, mass]
    linarith only [lower]
  have eq := coincide (fun i _ => (rule i).1) rev
  intro i
  exact ((rule i).2 (eq i (mem_univ i))).trans nx.symm

#print axioms balanced_fibers

/-- The mask of any Y-point gives a complementary pair of X-fibers. -/
theorem complementary_pair (cross : Cross X Y V)
    (balanced : ∀ i, 2 * (fiber X V i).card = X.card) {y : α}
    (hy : y ∈ Y) (two : (occ V y).card = 2) :
    ∃ i j : Idx, i ≠ j ∧ ∀ x ∈ X, x ∈ V i ↔ x ∉ V j := by
  obtain ⟨i, j, ij, eq⟩ := card_eq_two.mp two
  have pair (x : α) (hx : x ∈ X) : x ∈ V i ∨ x ∈ V j := by
    obtain ⟨t, xt, yt⟩ := cross x hx y (mem_union_right _ hy)
    have mem : t ∈ occ V y := mem_occ.mpr yt
    rw [eq, mem_insert, mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact .inl xt
    · exact .inr xt
  have sub : X ⊆ fiber X V i ∪ fiber X V j := by
    intro x hx
    rcases pair x hx with l | r
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, l⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx, r⟩)
  have dis : Disjoint (fiber X V i) (fiber X V j) := by
    have := card_union_add_card_inter (fiber X V i) (fiber X V j)
    have := card_le_card sub
    have := balanced i
    have := balanced j
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  refine ⟨i, j, ij, ?_⟩
  intro x hx
  exact ⟨fun xi xj => disjoint_left.mp dis (mem_inter.mpr ⟨hx, xi⟩)
    (mem_inter.mpr ⟨hx, xj⟩), fun xj => (pair x hx).resolve_right xj⟩

/-- Attainment of 15m/2 forces divisibility by four of the scale m. -/
theorem equality_case (pos : 0 < m) (nx : X.card = 9 * m) (ny : Y.card = 9 * m)
    (sep : Disjoint X Y) (cost : ∀ i, (V i).card ≤ B) (cross : Cross X Y V)
    (low : 2 * B ≤ 15 * m) : 2 * B = 15 * m ∧ 4 ∣ m := by
  obtain ⟨eq, three, two, mass⟩ := mask_sizes pos nx ny sep cost cross low
  have balanced := balanced_fibers nx ny sep cost cross low mass
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨i, j, ij, cover⟩ := complementary_pair cross balanced hy (two y hy)
  have hit := fun x hx y hy => cross x hx y (mem_union_left Y hy)
  have d := divisible balanced three hit ij cover
  exact ⟨eq, by omega⟩

/-- Exact lower bound for six vetoes on the fixed two-part support.
In the class m = 2 modulo 4 the half-integral lower bound is unattainable. -/
theorem lower (pos : 0 < m) (nx : X.card=9*m) (ny : Y.card=9*m)
    (sep : Disjoint X Y) (cost : ∀ i, (V i).card ≤ B) (cross : Cross X Y V) :
    (15*m+1)/2+(if m%4=2 then 1 else 0) ≤ B := by
  by_cases low : 2 * B ≤ 15 * m
  · have := equality_case pos nx ny sep cost cross low
    split <;> omega
  · split <;> omega

#print axioms equality_case
#print axioms lower
end MaskParity
