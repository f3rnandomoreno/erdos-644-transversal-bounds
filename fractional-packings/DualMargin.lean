import DualComplete

/-!
For integer intersections, every strict local inequality has a small
uniform margin. Keeping the margin allows a finite list to price every
member of a possibly infinite family.
-/
open Finset Cobertura
namespace FractionalDual
variable {ι α : Type*} [DecidableEq α] {m : ℕ} {H : Set (Finset α)}
variable {F : ι → Finset α}

private theorem triGain {h x y z : ℕ} {d : ℚ} (cost : 250*d < 1)
    (prev : Triangle (m:ℚ) h x y z) : Triangle ((m:ℚ)+d) h x y z := by
  have int : 5*m+h < 3*x ∨ 5*m+h < 3*y ∨ 5*m+h < 3*z ∨
      5*m+2*h < x+2*y+2*z ∨ 5*m+2*h < 2*x+y+2*z ∨ 5*m+2*h < 2*x+2*y+z := by
    unfold Triangle at prev
    exact_mod_cast prev
  unfold Triangle
  rcases int with e|e|e|e|e|e
  · left; have g : (5:ℚ)*m+h+1 ≤ 3*x := by exact_mod_cast Nat.succ_le_of_lt e
    linarith only [g,cost]
  · right; left; have g : (5:ℚ)*m+h+1 ≤ 3*y := by exact_mod_cast Nat.succ_le_of_lt e
    linarith only [g,cost]
  · right; right; left; have g : (5:ℚ)*m+h+1 ≤ 3*z := by exact_mod_cast Nat.succ_le_of_lt e
    linarith only [g,cost]
  · right; right; right; left
    have g : (5:ℚ)*m+2*h+1 ≤ x+2*y+2*z := by exact_mod_cast Nat.succ_le_of_lt e
    linarith only [g,cost]
  · right; right; right; right; left
    have g : (5:ℚ)*m+2*h+1 ≤ 2*x+y+2*z := by exact_mod_cast Nat.succ_le_of_lt e
    linarith only [g,cost]
  · right; right; right; right; right
    have g : (5:ℚ)*m+2*h+1 ≤ 2*x+2*y+z := by exact_mod_cast Nat.succ_le_of_lt e
    linarith only [g,cost]

private theorem atLeastOne {a b : ℕ} (prev : (a:ℚ) < b) : (a:ℚ)+1 ≤ b := by
  have n : a < b := Nat.cast_lt.mp prev
  exact_mod_cast Nat.succ_le_of_lt n

set_option maxHeartbeats 600000 in
theorem Initial.gain (T : Initial F m) {d : ℚ} (nn : 0 ≤ d) (cost : 250*d < 1) :
    Tests F ((m:ℚ)+d) where
  pos := add_pos_of_pos_of_nonneg T.pos nn
  tri i j l := triGain cost (T.tri i j l)
  four := by
    intro i j k l x y
    have h := T.old i j k l (by linarith only [x,nn]) y
    let a := 481*m
    let b := 160*(F i ∩ F k).card + 80*(F j ∩ F l).card +
      60*((F i ∩ F j).card+(F k ∩ F l).card+(F i ∩ F l).card+(F j ∩ F k).card)
    have h' : (a:ℚ) < b := by
      unfold two at h
      unfold a b
      push_cast
      linarith only [h]
    have g := atLeastOne h'
    let C := 8*(F i ∩ F k).card + 4*(F j ∩ F l).card +
      3*((F i ∩ F j).card+(F k ∩ F l).card+(F i ∩ F l).card+(F j ∩ F k).card)
    have z : ((24*m:ℕ):ℚ) < C := by
      unfold two at h
      unfold C
      push_cast
      linarith only [h,show 0 ≤ (m:ℚ) by exact_mod_cast Nat.zero_le m]
    have w := atLeastOne z
    unfold a b at g
    unfold C at w
    push_cast at g w
    unfold two
    linarith only [g,w,cost]
  refined := by
    intro i j k l x y
    have h := T.refined i j k l (by linarith only [x,nn]) y
    let a := 250*m
    let b := 72*(F i ∩ F k).card + 52*(F j ∩ F l).card +
      31*((F i ∩ F j).card+(F k ∩ F l).card+(F i ∩ F l).card+(F j ∩ F k).card)
    have h' : (a:ℚ) < b := by
      unfold two at h
      unfold a b
      push_cast
      linarith only [h]
    have g := atLeastOne h'
    unfold a b at g
    push_cast at g
    unfold two
    linarith only [g,cost]

#print axioms Initial.gain
end FractionalDual
