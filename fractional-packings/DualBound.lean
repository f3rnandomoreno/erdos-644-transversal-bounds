import DualFour
import DualPacking

/-!
Interface to the three published local lemmas. Both four-row bounds and all subsequent rational inequalities are derived internally.
-/
open Finset Cobertura
namespace FractionalDual
variable {ι α : Type*} [DecidableEq α] {m : ℕ} {H : Set (Finset α)}

def cardTwo (A B : Finset α) : ℚ := ((A ∩ B).card : ℚ)

/-- Consequences of the triangle, column and products lemmas
proved in F. Moreno Ruiz, Mean intersections and fractional transversals
for property (7,2), §§2–3. They are proved in DualComplete.lean. -/
structure Published (H : Set (Finset α)) (m : ℕ) : Prop where
  col : Query.ColumnInput H m
  prod : Query.ProductInput H m
  tri : ∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H,
    Triangle m (((A ∩ B) ∩ C).card : ℚ) (cardTwo A B) (cardTwo A C) (cardTwo B C)

structure Initial (F : ι → Finset α) (m : ℕ) : Prop extends Tests F (m:ℚ) where
  old : ∀ i j k l, 5*(m:ℚ)/3 ≤ two F i k → two F i k ≤ two F j l →
    (24+1/20)*(m:ℚ) < 8*two F i k+4*two F j l+
      3*(two F i j+two F k l+two F i l+two F j k)

theorem Published.tests (J : Published H m)
    (hp : P7 H) (hr : Resiste H (3*m+1)) (hm : 0 < m)
    (size : ∀ F ∈ H, F.card ≤ 4*m) (F : ι → Finset α) (mem : ∀ i, F i ∈ H) : Initial F m := by
  have both : ∀ i j k l, 5*(m:ℚ)/3 ≤ two F i k → two F i k ≤ two F j l →
      (481*(m:ℚ) < 160*two F i k+80*two F j l+
        60*(two F i j+two F k l+two F i l+two F j k)) ∧
      (250*(m:ℚ) < 72*two F i k+52*two F j l+
        31*(two F i j+two F k l+two F i l+two F j k)) := by
    intro i j k l a b
    have x : 5*m ≤ 3*(F i ∩ F k).card := by
      have h : 5*(m:ℚ) ≤ 3*two F i k := by linarith only [a]
      unfold two at h
      exact_mod_cast h
    have y : (F i ∩ F k).card ≤ (F j ∩ F l).card := Nat.cast_le.mp b
    have p := Query.original hp hr hm size J.col J.prod (mem i) (mem k) (mem j) (mem l) x y
    have q := Query.improved hp hr hm size J.col J.prod (mem i) (mem k) (mem j) (mem l) x y
    have e : Query.charge (F i) (F k) (F j) (F l) =
        (F i ∩ F j).card + (F k ∩ F l).card + (F i ∩ F l).card + (F j ∩ F k).card := by
      unfold Query.charge
      rw [inter_comm (F k) (F j)]
      omega
    rw [e] at p q
    unfold two
    exact ⟨by exact_mod_cast p,by exact_mod_cast q⟩
  refine ⟨⟨Nat.cast_pos.mpr hm,fun i j l => J.tri _ (mem i) _ (mem j) _ (mem l),?_,?_⟩,?_⟩
  · intro i j k l a b
    linarith only [(both i j k l a b).1, show (0:ℚ) < m by exact_mod_cast hm]
  · intro i j k l a b
    linarith only [(both i j k l a b).2]
  intro i j k l a b
  linarith only [(both i j k l a b).1]

/-- Every rational fractional matching, including zero weights, on any
finite list of rows from the ambient family satisfies this bound. -/
theorem bound [Fintype ι] {k : ℕ} (J : Published H m)
    (hp : P7 H) (hr : Resiste H (3*m+1)) (hm : 0 < m) (hk : 0 < k)
    (size : ∀ F ∈ H, F.card ≤ k) (rank : k ≤ 4*m)
    (F : ι → Finset α) (mem : ∀ i, F i ∈ H) (β : ι → ℚ) (nn : ∀ i, 0 ≤ β i)
    (cap : ∀ a : α, (∑ i, if a ∈ F i then β i else 0) ≤ 1) :
    125*(m:ℚ)*(∑ i, β i) < 124*k := by
  have sz : ∀ A ∈ H, A.card ≤ 4*m := fun A ha => (size A ha).trans rank
  apply packing (J.tests hp hr hm sz F mem).toTests (fun i => Nat.cast_le.mpr (size _ (mem i)))
    (Nat.cast_pos.mpr hk) (by exact_mod_cast rank) β nn
  intro a
  simpa only [inc,mul_ite,mul_one,mul_zero] using cap a

/-- At every positive rank and cap k ≤ 4m, the new coefficient is
strictly smaller than the earlier one. -/
theorem stronger (k m : ℚ) (hk : 0 < k) (hm : 0 < m) :
    124*k/(125*m) < 3600*k/(3601*m) := by
  rw [div_lt_div_iff₀ (by linarith only [hm]) (by linarith only [hm])]
  linarith only [mul_pos hk hm]

#print axioms Published.tests
#print axioms bound
#print axioms stronger
end FractionalDual
