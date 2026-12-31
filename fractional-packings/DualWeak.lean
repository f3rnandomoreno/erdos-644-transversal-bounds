import DualSingle

namespace FractionalDual
variable {s t x y u v a b c d : ℚ}

/-- The four weak triangles of a tetrahedron together with the two
uncrossing inequalities at a tight pair of opposite edges. -/
structure Faces (s t a b c d : ℚ) : Prop where
  S : s ≤ 19/20
  T : t ≤ 19/20
  ad : s+t ≤ a+d
  bc : s+t ≤ b+c
  ac : Weak s a c
  bd : Weak s b d
  ab : Weak t a b
  cd : Weak t c d

theorem Faces.row (W : Faces s t a b c d) : Faces s t c d a b :=
  ⟨W.S, W.T, by linarith only [W.bc], by linarith only [W.ad],
    W.ac.rev, W.bd.rev, W.cd, W.ab⟩

theorem Faces.col (W : Faces s t a b c d) : Faces s t b a d c :=
  ⟨W.S, W.T, W.bc, W.ad, W.bd, W.ac, W.ab.rev, W.cd.rev⟩

theorem Faces.trans (W : Faces s t a b c d) : Faces t s a c b d :=
  ⟨W.T, W.S, by linarith only [W.ad], by linarith only [W.bc], W.ab, W.cd, W.ac, W.bd⟩

/-- A direct form of the weak-face estimate from Moreno Ruiz, §5. -/
private theorem shortFace (W : Faces s t a b c d) (st : s ≤ t) (da : d ≤ a) :
    a-d < 2*(a+b+c+d-4)+s+t-2 := by
  by_cases bc : b ≤ c
  · rcases W.bd with p|p|p <;> linarith only [p, W.ad, W.bc, st, da, bc]
  rcases le_total (b-c) (t-s) with h | h
  · rcases le_total (b-c) (a-d) with h' | h'
    · rcases W.bd with p|p|p <;> linarith only [p, W.ad, W.bc, h, h', bc, st, da]
    · rcases W.ac with p|p|p <;> linarith only [p, W.ad, W.bc, h, h', bc, st, da]
  rcases le_total (t-s) (a-d) with h' | h'
  · rcases W.cd with p|p|p <;> linarith only [p, W.ad, W.bc, h, h', bc, st, da]
  · rcases W.ac with p|p|p <;> linarith only [p, W.ad, W.bc, h, h', bc, st, da]

private theorem oriented (W : Faces s t a b c d) (da : d ≤ a) :
    a-d < 2*(a+b+c+d-4)+s+t-2 := by
  rcases le_total s t with st | st
  · exact shortFace W st da
  linarith only [shortFace W.trans st da]

private theorem weakCorner (W : Faces s t a b c d) :
    1/31 < cost (19/90) (19/90) a b c d := by
  unfold cost
  rcases le_total d a with da | da
  · linarith only [oriented W da, W.ad, W.S, W.T, da]
  linarith only [oriented W.row.col da, W.ad, W.S, W.T, da]

private theorem alongRow (H : End s x u)
    (lo : 1/31 < cost (-(19/90)) v a b c d)
    (hi : 1/31 < cost (19/90) v a b c d) :
    1/31 < cost u v a b c d := by
  rcases H.lower.eq_or_lt with e|h
  · rwa [← e]
  have L := mul_le_mul_of_nonneg_left lo.le (sub_nonneg.mpr H.upper)
  have R := mul_lt_mul_of_pos_left hi (sub_pos.mpr h)
  unfold cost at L R ⊢
  linarith only [L, R]

/-- Bilinear interpolation reduces the whole square of endpoint weights
to its four corners. -/
theorem weak (H : End s x u) (J : End t y v) (W : Faces s t a b c d) :
    1/31 < cost u v a b c d := by
  have corner := weakCorner W
  have left := weakCorner W.row
  have right := weakCorner W.col
  have both := weakCorner W.row.col
  have lt1 : 1/31 < cost (-(19/90)) (19/90) a b c d := by
    rw [← rowFlip]
    simpa only [neg_neg] using left
  have lt2 : 1/31 < cost (19/90) (-(19/90)) a b c d := by
    rw [← colFlip]
    simpa only [neg_neg] using right
  have lt3 : 1/31 < cost (-(19/90)) (-(19/90)) a b c d := by
    rw [← rowFlip, ← colFlip]
    simpa only [neg_neg] using both
  have hi := alongRow H lt1 corner
  have lo := alongRow H lt3 lt2
  rw [← swap]
  exact alongRow J (by rw [swap]; exact lo) (by rw [swap]; exact hi)

#print axioms weak
end FractionalDual
