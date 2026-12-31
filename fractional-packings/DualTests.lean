import DualDescent

open Finset
namespace FractionalDual
variable {ι α : Type*} [DecidableEq α]

def two (F : ι → Finset α) (i j : ι) : ℚ := ((F i ∩ F j).card : ℚ)
def three (F : ι → Finset α) (i j l : ι) : ℚ := (((F i ∩ F j) ∩ F l).card : ℚ)

/-- Unsorted, unnormalized form of the triangle lemma in F. Moreno Ruiz.
Each alternative on sorted inputs entails one of these six inequalities. -/
def Triangle (m h x y z : ℚ) : Prop :=
  5*m+h < 3*x ∨ 5*m+h < 3*y ∨ 5*m+h < 3*z ∨
  5*m+2*h < x+2*y+2*z ∨ 5*m+2*h < 2*x+y+2*z ∨ 5*m+2*h < 2*x+2*y+z

/-- Three explicit input inequalities. The triangle and old linear
inequality are in Moreno Ruiz, §§2–4. Both four-row tests are derived from the
products and column lemmas with P7 and resistance in DualFour. The interface
to the three local inputs is explicit in DualBound. -/
structure Tests (F : ι → Finset α) (m : ℚ) : Prop where
  pos : 0 < m
  tri : ∀ i j l, Triangle m (three F i j l) (two F i j) (two F i l) (two F j l)
  four : ∀ i j k l, 5*m/3 ≤ two F i k → two F i k ≤ two F j l →
    (24+1/22)*m < 8*two F i k+4*two F j l+
      3*(two F i j+two F k l+two F i l+two F j k)

  refined : ∀ i j k l, 5*m/3 ≤ two F i k → two F i k ≤ two F j l →
    m/31+5*(two F j l-two F i k)/31 < two F i k+two F j l+
      (two F i j+two F k l+two F i l+two F j k)/2-4*m

variable {F : ι → Finset α} {m : ℚ}

theorem three_nn (i j l : ι) : 0 ≤ three F i j l := Nat.cast_nonneg _

theorem Tests.meanTriple (T : Tests F m) (large : ∀ i j, (19/20)*m < two F i j)
    (i j l : ι) :
    three F i j l ≤ two F i j + two F i l + two F j l - (57/20)*m := by
  have x := large i j
  have y := large i l
  have z := large j l
  have a : three F i j l ≤ two F i j := by
    exact Nat.cast_le.mpr (card_le_card inter_subset_left)
  have b : three F i j l ≤ two F i l := by
    apply Nat.cast_le.mpr
    exact card_le_card (inter_subset_inter inter_subset_left (Subset.refl _))
  have c : three F i j l ≤ two F j l := by
    apply Nat.cast_le.mpr
    exact card_le_card (inter_subset_inter inter_subset_right (Subset.refl _))
  rcases T.tri i j l with t|t|t|t|t|t <;> linarith only [x,y,z,a,b,c,T.pos,t]

def Tests.geometry (T : Tests F m) : Geometry ι where
  w := fun i j => two F i j / m
  nn := fun _ _ => div_nonneg (Nat.cast_nonneg _) T.pos.le
  sym := by
    intro i j
    unfold two
    rw [inter_comm]
  tri := by
    intro i j l x y z
    have a := (div_le_iff₀ T.pos).mp x
    have b := (div_le_iff₀ T.pos).mp y
    have c := (div_le_iff₀ T.pos).mp z
    have n : 0 ≤ three F i j l := three_nn _ _ _
    have e1 := div_mul_cancel₀ (two F i j) T.pos.ne'
    have e2 := div_mul_cancel₀ (two F i l) T.pos.ne'
    have e3 := div_mul_cancel₀ (two F j l) T.pos.ne'
    rcases T.tri i j l with h|h|h|h|h|h
    · exfalso; linarith only [a,n,h]
    · exfalso; linarith only [b,n,h]
    · exfalso; linarith only [c,n,h]
    · left; apply lt_of_mul_lt_mul_right _ T.pos.le; linarith only [h,n,e1,e2,e3]
    · right; left; apply lt_of_mul_lt_mul_right _ T.pos.le; linarith only [h,n,e1,e2,e3]
    right; right; apply lt_of_mul_lt_mul_right _ T.pos.le; linarith only [h,n,e1,e2,e3]
  geom := by
    intro i j k l a b
    have x := (le_div_iff₀ T.pos).mp a
    have y := mul_le_mul_of_nonneg_right b T.pos.le
    rw [div_mul_cancel₀ _ T.pos.ne', div_mul_cancel₀ _ T.pos.ne'] at y
    have h := T.four i j k l (by linarith only [x]) y
    apply lt_of_mul_lt_mul_right _ T.pos.le
    linarith only [h, div_mul_cancel₀ (two F i j) T.pos.ne',div_mul_cancel₀ (two F i k) T.pos.ne',
      div_mul_cancel₀ (two F i l) T.pos.ne',div_mul_cancel₀ (two F j k) T.pos.ne',
      div_mul_cancel₀ (two F j l) T.pos.ne',div_mul_cancel₀ (two F k l) T.pos.ne']

  fine := by
    intro i j k l a b
    have x := (le_div_iff₀ T.pos).mp a
    have y := mul_le_mul_of_nonneg_right b T.pos.le
    rw [div_mul_cancel₀ _ T.pos.ne', div_mul_cancel₀ _ T.pos.ne'] at y
    have h := T.refined i j k l (by linarith only [x]) y
    apply lt_of_mul_lt_mul_right _ T.pos.le
    linarith only [h, div_mul_cancel₀ (two F i j) T.pos.ne',div_mul_cancel₀ (two F i k) T.pos.ne',
      div_mul_cancel₀ (two F i l) T.pos.ne',div_mul_cancel₀ (two F j k) T.pos.ne',
      div_mul_cancel₀ (two F j l) T.pos.ne',div_mul_cancel₀ (two F k l) T.pos.ne']

#print axioms Tests.geometry
#print axioms Tests.meanTriple
end FractionalDual
