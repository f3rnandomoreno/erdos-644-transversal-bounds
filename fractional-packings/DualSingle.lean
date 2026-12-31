import DualFrame

namespace FractionalDual
variable {s t x y u v a b c d : ℚ}

/-- The weak branch of the three-row inequality. -/
def Weak (i j k : ℚ) : Prop :=
  5 < i+2*j+2*k ∨ 5 < 2*i+j+2*k ∨ 5 < 2*i+2*j+k

theorem Weak.rev (W : Weak s a b) : Weak s b a := by
  unfold Weak at *
  rcases W with w|w|w
  · left; linarith only [w]
  · right; right; linarith only [w]
  · right; left; linarith only [w]

theorem Weak.sum (W : Weak s a b) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    5/2 < s+a+b := by
  rcases W with w|w|w <;> linarith only [w, hs, ha, hb]

private theorem mixedPos (H : End s x u) (hu : 0 ≤ u)
    (la : (19/20+s-x)/2 ≤ a) (lb : (19/20+s+x)/2 ≤ b)
    (tri : 5/3 < a ∨ 5/3 < b ∨ Weak s a b) :
    1/62 < halfCost u a b := by
  have pm : 0 ≤ 1-u := by linarith only [H.upper]
  have sx := mul_nonneg H.nn hu
  have sy := mul_nonneg (show 0 ≤ 1-s by linarith only [H.cap]) hu
  have up : 0 ≤ 19/20-9/2*u := by linarith only [H.upper]
  unfold halfCost
  rcases tri with h|h|h
  · have a1 := mul_nonneg pm (sub_nonneg.mpr h.le)
    have b1 := mul_nonneg H.positive.le
      (show 0 ≤ b-(19/40+7/4*u) by linarith only [lb, H.tilt, sy, H.nn])
    linarith only [a1, b1, hu, sq_nonneg u]
  · have a1 := mul_nonneg pm
      (show 0 ≤ a-(19/20-9/2*u)/2 by linarith only [la, H.tilt, sx, H.nn])
    have b1 := mul_nonneg H.positive.le (sub_nonneg.mpr h.le)
    have r := mul_nonneg (sub_nonneg.mpr H.upper) up
    linarith only [a1, b1, r, H.upper]
  · have sa : s ≤ a := by linarith only [H.hi, la]
    have sb : s ≤ b := by linarith only [H.lo, lb]
    have ab : 5 < s+2*a+2*b := by
      rcases h with z|z|z <;> linarith only [z, sa, sb]
    have pa := mul_nonneg pm (sub_nonneg.mpr ab.le)
    have pb := mul_nonneg hu (show 0 ≤ b-19/40 by
      linarith only [lb, H.tilt, sy, H.nn, hu])
    have e := mul_nonneg (sub_nonneg.mpr H.upper)
      (show 0 ≤ 1-s by linarith only [H.cap])
    linarith only [pa, pb, e, H.tilt_bound, H.cap]

theorem mixed (H : End s x u)
    (la : (19/20+s-x)/2 ≤ a) (lb : (19/20+s+x)/2 ≤ b)
    (tri : 5/3 < a ∨ 5/3 < b ∨ Weak s a b) :
    1/62 < halfCost u a b := by
  rcases le_total 0 u with h | h
  · exact mixedPos H h la lb tri
  have ht : 5/3 < b ∨ 5/3 < a ∨ Weak s b a := by
    rcases tri with t|t|t
    · exact Or.inr (Or.inl t)
    · exact Or.inl t
    · exact Or.inr (Or.inr t.rev)
  have f := mixedPos H.flip (neg_nonneg.mpr h)
    (by linarith only [lb] : (19/20+s- -x)/2 ≤ b) (by linarith only [la]) ht
  unfold halfCost at *
  linarith only [f]

/-- Two strong entries in the first row. -/
theorem adjacent (H : End s x u) (J : End t y v)
    (ha : 5/3 ≤ a) (hb : 5/3 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (cd : Weak t c d) : 1/31 < cost u v a b c d := by
  have l := J.tilt_bound
  have r := J.flip.tilt_bound
  have cd1 := cd.sum J.nn hc hd
  have L := mul_nonneg hc (sub_nonneg.mpr l)
  have R := mul_nonneg hd (sub_nonneg.mpr r)
  have T := mul_nonneg (sub_nonneg.mpr J.cap) J.nn
  have M := mul_nonneg (show 0 ≤ 1-(19/20-t)*(2/7) by linarith only [J.nn])
    (sub_nonneg.mpr cd1.le)
  have fir := mul_nonneg H.positive.le
    (show 0 ≤ (1-v)*c+(1+v)*d-31/20 by linarith only [T, M, L, R, J.cap])
  have A := mul_nonneg (show 0 ≤ (1-u)*(1-v) by linarith only [H.flip.corner J.flip])
    (sub_nonneg.mpr ha)
  have B := mul_nonneg (show 0 ≤ (1-u)*(1+v) by linarith only [H.flip.corner J])
    (sub_nonneg.mpr hb)
  unfold cost
  linarith only [fir, A, B, H.upper]

#print axioms mixed
#print axioms adjacent
end FractionalDual
