import DualOpposite

namespace FractionalDual
variable {s t x y u v a b c d : ℚ}

private theorem diffSmall (H : End s x u) (J : End t y v) :
    0 ≤ 5/2*(u*v)+(u-v)*(x-y) := by
  rcases le_total (u*v) 0 with hn | hn
  · linarith only [H.diff_opposite J hn, hn]
  linarith only [H.diff J, hn]

private theorem diffLarge (H : End s x u) (J : End t y v) (hw : 0 ≤ u+v+2*(u*v)) :
    8*(u+v)^2 ≤ 5*(u*v)+2*(x+y)*(u+v+2*(u*v))+6*(u-v)*(x-y) := by
  have as0 : 0 ≤ 1-s := by linarith only [H.cap]
  have at0 : 0 ≤ 1-t := by linarith only [J.cap]
  rcases le_total (u*v) 0 with hn | hn
  · have xu := congrArg (fun z : ℚ => z*(u+v)) H.tilt
    have yv := congrArg (fun z : ℚ => z*(u+v)) J.tilt
    have a1 := mul_nonneg as0 (sq_nonneg u)
    have b1 := mul_nonneg at0 (sq_nonneg v)
    have a2 := mul_nonpos_of_nonneg_of_nonpos H.nn hn
    have b2 := mul_nonpos_of_nonneg_of_nonpos J.nn hn
    have a3 := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2-x-y by linarith only [H.hi,J.hi,H.nn,J.nn]) hn
    linarith only [xu,yv,a1,b1,a2,b2,a3,H.diff3 J hn,hn,sq_nonneg (u+v)]
  have w : 0 ≤ u+v := by
    by_contra! h
    have p := mul_neg_of_neg_of_pos h (show 0 < 2+u+v by linarith only [H.lower,J.lower])
    linarith only [p, hw, sq_nonneg (u-v)]
  have xu := congrArg (fun z : ℚ => z*(u+v+2*(u*v))) H.tilt
  have yv := congrArg (fun z : ℚ => z*(u+v+2*(u*v))) J.tilt
  have a1 := mul_nonneg as0 (show 0 ≤ u*(u+v+2*(u*v)) by
    have p := mul_nonneg hn (show 0 ≤ 1+2*u by linarith only [H.lower])
    linarith only [p, sq_nonneg u])
  have b1 := mul_nonneg at0 (show 0 ≤ v*(u+v+2*(u*v)) by
    have p := mul_nonneg hn (show 0 ≤ 1+2*v by linarith only [J.lower])
    linarith only [p, sq_nonneg v])
  linarith only [xu,yv,a1,b1,mul_nonneg w hn,H.diff2 J,hn,sq_nonneg (u-v)]

/- Exactly one strong entry, in the top left. The two weak faces opposite
its endpoints have sums greater than 5/2. -/
set_option maxHeartbeats 800000 in
theorem lone (H : End s x u) (J : End t y v)
    (lb : (s+t-x+y)/2 ≤ b) (lc : (s+t+x-y)/2 ≤ c) (ld : (s+t+x+y)/2 ≤ d)
    (ha : 5/3 ≤ a) (hd : d ≤ 5/3) (bd : 5/2 < s+b+d) (cd : 5/2 < t+c+d) :
    1/31 < cost u v a b c d := by
  have A := mul_nonneg (show 0 ≤ (1-u)*(1-v) by linarith only [H.flip.corner J.flip])
    (sub_nonneg.mpr ha)
  have E : 0 ≤ b+c-s-t := by linarith only [lb,lc]
  have M : 5 ≤ 2*d+b+c+s+t := by linarith only [bd, cd]
  have q : 0 ≤ (1+u)*(1+v) := by linarith only [H.corner J]
  rcases le_total (u+v+2*(u*v)) 0 with hw | hw
  · have off := offLower (a := a) (d := d) (u := u) (v := v) (w := (1-u*v)/2) lb lc
      (by linarith only [H.flip.corner J, H.product_lower J])
      (by linarith only [H.corner J.flip, H.product_lower J])
    have m1 := mul_nonneg q (sub_nonneg.mpr M)
    have m2 := mul_nonpos_of_nonpos_of_nonneg hw
      (show 0 ≤ b+c+s+t-5/3 by linarith only [M, hd])
    linarith only [off, A, m1, m2, diffSmall H J]
  have off := offLower (a := a) (d := d) (u := u) (v := v) (w := (1+u)*(1+v)/2) lb lc
    (by
      have p := mul_nonneg J.positive.le (show 0 ≤ 1-3*u by linarith only [H.upper])
      linarith only [p])
    (by
      have p := mul_nonneg H.positive.le (show 0 ≤ 1-3*v by linarith only [J.upper])
      linarith only [p])
  have z1 := mul_pos (show 0 < 2*(1-u*v)+(1+u)*(1+v) by
    linarith only [q, H.product_upper J]) (show 0 < 2*d+b+c+s+t-5 by linarith only [bd,cd])
  have z2 := mul_nonneg hw (show 0 ≤ 2*d+b+c-s-t-(s+t+x+y) by linarith only [ld,E])
  linarith only [off, A, z1,z2,diffLarge H J hw,sq_nonneg (16*(u+v)-5)]

#print axioms lone
end FractionalDual
