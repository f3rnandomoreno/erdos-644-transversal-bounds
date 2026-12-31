import DualFrame

namespace FractionalDual
variable {s t x y u v a b c d : ℚ}

/-- Off-diagonal slack above the potential constraints can be charged at
any price below both off-diagonal weights. -/
theorem offLower {w : ℚ}
    (lb : (s+t-x+y)/2 ≤ b) (lc : (s+t+x-y)/2 ≤ c)
    (wb : w ≤ (1-u)*(1+v)) (wc : w ≤ (1+u)*(1-v)) :
    (1-u)*(1-v)*(a-1)+(1+u)*(1+v)*(d-1) +
      (1-u*v)*(s+t-2)+(u-v)*(x-y)+w*(b+c-s-t) ≤ cost u v a b c d := by
  have B := mul_nonneg (sub_nonneg.mpr wb) (sub_nonneg.mpr lb)
  have C := mul_nonneg (sub_nonneg.mpr wc) (sub_nonneg.mpr lc)
  unfold cost
  linarith only [B, C]

private theorem coefOpp (H : End s x u) (J : End t y v) (hn : u*v ≤ 0) :
    1/10 ≤ (1+u*v)/3+u+v := by
  by_cases hu : 0 ≤ u
  · linarith only [hu, J.lower, H.product_lower J]
  have hv : 0 ≤ v := by
    by_contra! h
    linarith only [mul_pos_of_neg_of_neg (not_le.mp hu) h, hn]
  linarith only [hv, H.lower, H.product_lower J]

private theorem premium (H : End s x u) (J : End t y v)
    (hw : u+v < -(19/90)) (gap : 41/200 ≤ d-a) (narrow : d-a ≤ 6/5) :
    451/18000 ≤ 2*(u*v)+((1+u)*(1+v)-2/3)*(d-a) := by
  have p := mul_nonneg (sub_nonneg.mpr H.lower) (sub_nonneg.mpr J.lower)
  rcases le_total (2/3) ((1+u)*(1+v)) with h | h
  · have z := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr gap)
    linarith only [p, z, hw]
  have z := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr narrow)
  linarith only [p, z, H.lower,J.lower]

/- Opposite strong contacts. The earlier linear inequality is geom and
the sharpened inequality is fine. They are used on complementary ranges. -/
set_option maxHeartbeats 800000 in
theorem opposite (H : End s x u) (J : End t y v)
    (lb : (s+t-x+y)/2 ≤ b) (lc : (s+t+x-y)/2 ≤ c)
    (ha : 5/3 ≤ a) (ord : a ≤ d)
    (geom : 24+1/22 < 8*a+4*d+3*(s+t+b+c))
    (fine : 1/31+5*(d-a)/31 < a+d+(s+t+b+c)/2-4) :
    1/31 < cost u v a b c d := by
  have off := offLower (a := a) (d := d) (u := u) (v := v) (w := 1/2) lb lc
    (by linarith only [H.flip.corner J]) (by linarith only [H.corner J.flip])
  have es : 0 ≤ b+c-s-t := by linarith only [lb,lc]
  have base : 0 ≤ s+t := by linarith only [H.nn, J.nn]
  by_cases near : d-a ≤ 41/200
  · have mix : 0 ≤ 5*(d-a)/31 + (u+v)*(d-a) + (8/25)*(u+v)^2 := by
      have pay := mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr near)
      linarith only [pay, ord, sq_nonneg (25*(d-a)+16*(u+v))]
    rcases le_total (u*v) 0 with hn | hn
    · have g := mul_lt_mul_of_pos_left fine
        (show 0 < 1+u*v by linarith only [H.product_lower J])
      have he := mul_nonpos_of_nonpos_of_nonneg hn es
      have hs := mul_nonpos_of_nonpos_of_nonneg hn base
      have rem := mul_nonpos_of_nonpos_of_nonneg hn
        (show 0 ≤ 1 - (1/31+5*(d-a)/31) by linarith only [near])
      linarith only [g,he,hs,rem,mix,H.diff3 J hn,off,hn,sq_nonneg (u+v)]
    have low := mul_nonneg hn
      (show 0 ≤ a+d-s-t-43/30 by linarith only [H.cap,J.cap,ha,ord])
    linarith only [fine,mix,off,low,H.diff2 J,hn,sq_nonneg (u-v)]
  have gap := le_of_not_ge near
  rcases le_total (u*v) 0 with hn | hn
  · have g := mul_lt_mul_of_pos_left geom
      (show 0 < 1+u*v by linarith only [H.product_lower J])
    have low : -(19/90) ≤ u+v := by
      by_cases hu : 0 ≤ u
      · linarith only [hu,J.lower]
      have hv : 0 ≤ v := by
        by_contra! h
        linarith only [mul_pos_of_neg_of_neg (not_le.mp hu) h, hn]
      linarith only [hv,H.lower]
    have co := mul_nonneg (show 0 ≤ (1+u*v)/3+u+v by linarith only [coefOpp H J hn]) (sub_nonneg.mpr gap)
    have he := mul_nonpos_of_nonpos_of_nonneg hn es
    have hs := mul_nonpos_of_nonpos_of_nonneg hn base
    linarith only [g, co, he, hs, H.diff_opposite J hn, off, hn, gap, low, hn, H.product_lower J,coefOpp H J hn]
  have hs := mul_nonpos_of_nonneg_of_nonpos hn (show s+t-2 ≤ 0 by
    linarith only [H.cap, J.cap])
  have aa := mul_nonneg hn (sub_nonneg.mpr ha)
  by_cases wide : 6/5 ≤ d-a
  · have ad := mul_nonneg (show 0 ≤ 1+u*v by linarith only [hn]) (sub_nonneg.mpr ha)
    have q := H.corner J
    have qd := mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr wide)
    linarith only [ad, q, wide, qd, off, H.diff J, base, es, hs, hn]
  by_cases tilt : -(19/90) ≤ u+v
  · have inc := mul_nonneg (show 0 ≤ u+v+u*v+19/90 by linarith only [hn,tilt])
      (sub_nonneg.mpr ord)
    linarith only [geom,off,gap,inc,H.diff J,aa,hs,hn]
  have rem := mul_nonneg hn (show 0 ≤ 6/5-s-t by
    linarith only [H.flip.tilt_bound,J.flip.tilt_bound,tilt])
  have co := premium H J (lt_of_not_ge tilt) gap (le_of_not_ge wide)
  linarith only [geom,off,rem,co,H.diff J,aa,hn]

#print axioms opposite
end FractionalDual
