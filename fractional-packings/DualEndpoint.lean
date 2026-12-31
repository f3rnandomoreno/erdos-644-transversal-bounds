import DualEncode

/-!
A finite rational cover at the improved endpoint, including infinite H.
The proof uses integral incidence counts and minimization on finite traces.
-/
open Finset Cobertura
namespace FractionalDual.Lists
open TraceLP
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)} {k m : ℕ}

private theorem squeeze {x y : ℚ} (h : ∀ R : ℕ, (R:ℚ)*x < R*y+1) : x ≤ y := by
  by_contra! p
  let d := x-y
  have num : 1 ≤ d.num := Rat.num_pos.mpr (sub_pos.mpr p)
  have low : (1:ℚ) ≤ d.num := by exact_mod_cast num
  have g : (x-y)*(d.den:ℚ) = d.num := d.mul_den_eq_num
  linarith only [low,g,h d.den]

/-- The improved mass and support bounds hold simultaneously for a
single rational cover on a finite set of points of the original H. -/
theorem endpoint (hp : P7 H) (hr : Resiste H (3*m+1))
    (hm : 0 < m) (hk : 0 < k) (size : ∀ F ∈ H, F.card ≤ k) (rank : k ≤ 4*m) :
    ∃ (S : Finset α) (v : α → ℚ), (250*m+1)*S.card ≤ 248*k*k ∧
      (∀ a, 0 ≤ v a) ∧ (∀ a ∉ S, v a = 0) ∧ (∀ A ∈ H, 1 ≤ ∑ a ∈ A, v a) ∧
      (250*(m:ℚ)+1)*(∑ a ∈ S, v a) ≤ 248*k := by
  let ι := Fin (4*k+1)
  have approx (R : ℕ) : ∃ (T : Finset (Finset ι)) (x : Vec ι),
      lifts H T ∧ covers T x ∧ (R:ℚ)*(250*m+1)*val univ x < R*(248*(k:ℚ))+1 := by
    obtain ⟨S,w,num,nn,off,hit,_,near⟩ := nearCover hp hr hm hk size rank R
    have cap : S.card ≤ 4*k := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 250*m+1 by omega)
      linarith only [num,Nat.mul_le_mul_right k rank,Nat.zero_le (m*k),Nat.zero_le k]
    have room : Fintype.card S ≤ Fintype.card ι := by
      rw [Fintype.card_coe,Fintype.card_fin]
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
    obtain ⟨T,x,lu,cov,eq⟩ := encode S w e (0 : Fin (4*k+1)) nn off hit
    exact ⟨T,x,lu,cov,by rw [eq]; exact near⟩
  obtain ⟨U,u,lu,hu,_⟩ := approx 0
  obtain ⟨c,realized,small⟩ := finiteMinimum (H:=H) (ι:=ι) ⟨U,u,lu,hu⟩
  have mp : 0 ≤ 250*(m:ℚ)+1 := by linarith only [Nat.cast_nonneg (α:=ℚ) m]
  have mass : (250*(m:ℚ)+1)*c ≤ 248*k := by
    apply squeeze
    intro R
    obtain ⟨T,x,lt,cov,h⟩ := approx R
    rw [← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (small T x lt cov)
      (mul_nonneg (Nat.cast_nonneg _) mp)) h
  obtain ⟨Y,w,nn,off,hit,cap⟩ := realized
  obtain ⟨S,v,_,pos,out,hits,le,num⟩ := prune size Y w nn off hit
  have upper := (mul_le_mul_of_nonneg_left (le.trans cap) mp).trans mass
  have count : (250*(m:ℚ)+1)*S.card ≤ 248*(k:ℚ)*k := by
    linarith only [mul_le_mul_of_nonneg_left num mp,
      mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg (α:=ℚ) k)]
  exact ⟨S,v,by exact_mod_cast count,pos,out,hits,upper⟩

#print axioms endpoint
end FractionalDual.Lists
