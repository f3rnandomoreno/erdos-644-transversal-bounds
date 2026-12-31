import Pressure
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Numerical refinement of F. Moreno Ruiz, Mean intersections and fractional
transversals for property (7,2), §5.  All numbers here are exact rationals.
The input inequalities from §§2–4 are stated explicitly in the later modules.
-/
namespace FractionalDual

/-- Two nonnegative potentials, with sum 19/20 - s and difference x,
induce endpoint weights 1-u and 1+u. -/
structure End (s x u : ℚ) : Prop where
  nn : 0 ≤ s
  cap : s ≤ 19 / 20
  lo : s - 19 / 20 ≤ x
  hi : x ≤ 19 / 20 - s
  tilt : x = (9 / 2 - s) * u

variable {s t x y u v : ℚ}

theorem End.flip (H : End s x u) : End s (-x) (-u) :=
  ⟨H.nn, H.cap, by linarith only [H.hi], by linarith only [H.lo],
    by linarith only [H.tilt]⟩

theorem End.upper (H : End s x u) : u ≤ 19 / 90 := by
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < 9 / 2 - s by linarith only [H.cap])
  linarith only [H.tilt, H.nn, H.hi]

theorem End.lower (H : End s x u) : -(19 / 90) ≤ u := by linarith only [H.flip.upper]

theorem End.tilt_bound (H : End s x u) : u ≤ (19 / 20 - s) * (2 / 7) := by
  have p := mul_nonneg (show (0 : ℚ) ≤ 1 - s by linarith only [H.cap])
    (show (0 : ℚ) ≤ 19 / 20 - s by linarith only [H.cap])
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < 9 / 2 - s by linarith only [H.cap])
  linarith only [H.tilt, p, H.hi]

theorem End.product_upper (H : End s x u) (J : End t y v) : u * v ≤ 1 / 20 := by
  rcases le_total 0 u with h | h
  · have a := mul_le_mul_of_nonneg_left J.upper h
    linarith only [a, H.upper]
  · have a := mul_le_mul_of_nonpos_left J.lower h
    linarith only [a, H.lower]

theorem End.product_lower (H : End s x u) (J : End t y v) : -(1 / 20) ≤ u * v := by
  linarith only [H.product_upper J.flip]

theorem End.positive (H : End s x u) : 0 < 1 + u := by linarith only [H.lower]

theorem End.corner (H : End s x u) (J : End t y v) :
    31 / 50 ≤ (1 + u) * (1 + v) := by
  have a := mul_le_mul_of_nonneg_left J.lower H.positive.le
  linarith only [H.lower, a]

/-- Difference between the weighted and unweighted off-diagonal terms.
The factor 1/12 controls the mismatch of the two rational slopes. -/
theorem End.diff (H : End s x u) (J : End t y v) :
    -(u * v / 12) ≤ (u - v) * (x - y) := by
  have ax := congrArg (fun z : ℚ => (u-v) * z) H.tilt
  have ay := congrArg (fun z : ℚ => (u-v) * z) J.tilt
  have h := mul_nonneg (show (0 : ℚ) ≤ (9 / 2 - s) + (9 / 2 - t) - 7 by
    linarith only [H.cap, J.cap]) (sq_nonneg (u-v))
  have a := mul_nonneg (show (0 : ℚ) ≤ 1 + t - s by
    linarith only [H.cap, J.nn]) (sq_nonneg (12*(u-v)+(u+v)))
  have b := mul_nonneg (show (0 : ℚ) ≤ 1 - t + s by
    linarith only [J.cap, H.nn]) (sq_nonneg (12*(u-v)-(u+v)))
  linarith only [ax, ay, h, a, b, sq_nonneg (u-v)]

theorem End.diff_opposite (H : End s x u) (J : End t y v) (hn : u * v ≤ 0) :
    -14 * (u * v) ≤ (u - v) * (x - y) := by
  have ax := congrArg (fun z : ℚ => (u-v) * z) H.tilt
  have ay := congrArg (fun z : ℚ => (u-v) * z) J.tilt
  have a := mul_nonneg (show (0 : ℚ) ≤ 1 - s by linarith only [H.cap])
    (show 0 ≤ u^2-u*v by linarith only [sq_nonneg u, hn])
  have b := mul_nonneg (show (0 : ℚ) ≤ 1 - t by linarith only [J.cap])
    (show 0 ≤ v^2-u*v by linarith only [sq_nonneg v, hn])
  linarith only [ax, ay, a, b, sq_nonneg (u+v)]

theorem End.diff2 (H : End s x u) (J : End t y v) :
    (u-v)^2 - u*v/8 ≤ (u - v) * (x - y) := by
  have ax := congrArg (fun z : ℚ => (u-v) * z) H.tilt
  have ay := congrArg (fun z : ℚ => (u-v) * z) J.tilt
  have h := mul_nonneg (show (0 : ℚ) ≤ (9 / 2 - s) + (9 / 2 - t) - 7 by
    linarith only [H.cap, J.cap]) (sq_nonneg (u-v))
  have a := mul_nonneg (show (0 : ℚ) ≤ 1 + t - s by
    linarith only [H.cap, J.nn]) (sq_nonneg (8*(u-v)+(u+v)))
  have b := mul_nonneg (show (0 : ℚ) ≤ 1 - t + s by
    linarith only [J.cap, H.nn]) (sq_nonneg (8*(u-v)-(u+v)))
  linarith only [ax, ay, h, a, b, sq_nonneg (u-v)]

theorem End.diff3 (H : End s x u) (J : End t y v) (hn : u * v ≤ 0) :
    (7/2)*(u-v)^2 ≤ (u - v) * (x - y) := by
  have ax := congrArg (fun z : ℚ => (u-v) * z) H.tilt
  have ay := congrArg (fun z : ℚ => (u-v) * z) J.tilt
  have a := mul_nonneg (show (0 : ℚ) ≤ 1 - s by linarith only [H.cap])
    (show 0 ≤ u^2-u*v by linarith only [sq_nonneg u, hn])
  have b := mul_nonneg (show (0 : ℚ) ≤ 1 - t by linarith only [J.cap])
    (show 0 ≤ v^2-u*v by linarith only [sq_nonneg v, hn])
  linarith only [ax, ay, a, b]

/-- Four times the excess of the mean between two tilted pairs. -/
def cost (u v a b c d : ℚ) :=
  (1-u)*(1-v)*(a-1) + (1-u)*(1+v)*(b-1) +
  (1+u)*(1-v)*(c-1) + (1+u)*(1+v)*(d-1)

/-- Centered expression with one endpoint left unpaired. -/
def halfCost (u a b : ℚ) := (1-u)*(a-1)+(1+u)*(b-1)

theorem swap (u v a b c d : ℚ) : cost v u a c b d = cost u v a b c d := by
  unfold cost
  ring

theorem rowFlip (u v a b c d : ℚ) : cost (-u) v c d a b = cost u v a b c d := by
  unfold cost
  ring

theorem colFlip (u v a b c d : ℚ) : cost u (-v) b a d c = cost u v a b c d := by
  unfold cost
  ring

#print axioms End.diff
#print axioms End.diff_opposite
end FractionalDual
