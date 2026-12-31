import DualCover

/-!
Support reduction for nonnegative rational covers of hypergraphs of
bounded rank. Each step removes a point of minimum weight and rescales
the remaining weights. No duality or bound on the ambient type is used.
-/

open Finset Cobertura
namespace FractionalDual.Lists
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)} {k m : ℕ}

private theorem den_pos {k n c t : ℚ} (kn : 0 ≤ k) (nn : 0 ≤ n)
    (below : n*t ≤ c) (many : k*c < n) : 0 < 1-k*t := by
  by_contra! h
  have g := mul_le_mul_of_nonneg_left (show 1 ≤ k*t by linarith only [h]) nn
  linarith only [g,mul_le_mul_of_nonneg_left below kn,many]

/-- Every finite rational cover of total mass c admits a cover of no
greater mass, on at most k times its new mass many points. -/
theorem prune (rank : ∀ A ∈ H, A.card ≤ k) (Y : Finset α) (w : α → ℚ)
    (nn : ∀ a, 0 ≤ w a) (off : ∀ a ∉ Y, w a = 0)
    (hit : ∀ A ∈ H, 1 ≤ ∑ a ∈ A, w a) :
    ∃ (S : Finset α) (v : α → ℚ), S ⊆ Y ∧
      (∀ a, 0 ≤ v a) ∧ (∀ a ∉ S, v a = 0) ∧
      (∀ A ∈ H, 1 ≤ ∑ a ∈ A, v a) ∧
      (∑ a ∈ S, v a) ≤ (∑ a ∈ Y, w a) ∧
      (S.card:ℚ) ≤ k*(∑ a ∈ S, v a) := by
  induction Y using Finset.strongInductionOn generalizing w with
  | _ Y ih =>
    by_cases small : (Y.card:ℚ) ≤ k*(∑ a ∈ Y, w a)
    · exact ⟨Y,w,Subset.rfl,nn,off,hit,le_rfl,small⟩
    have many := lt_of_not_ge small
    have kn : 0 ≤ (k:ℚ) := Nat.cast_nonneg _
    have nonempty : Y.Nonempty := by
      have z := mul_nonneg kn (sum_nonneg (s:=Y) (fun a _ => nn a))
      exact card_pos.mp (Nat.cast_pos.mp (z.trans_lt many))
    obtain ⟨x,hx,low⟩ := exists_min_image Y w nonempty
    have avg : (Y.card:ℚ)*w x ≤ ∑ a ∈ Y, w a := by
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum low
    let d := 1-(k:ℚ)*w x
    have dp : 0 < d := den_pos kn (Nat.cast_nonneg _) avg many
    let u : α → ℚ := fun a => max (w a - w x) 0 / d
    have nu (a : α) : 0 ≤ u a := div_nonneg (le_max_right _ _) dp.le
    have atY (a : α) (ha : a ∈ Y) : u a * d = w a-w x := by
      unfold u
      rw [div_mul_cancel₀ _ dp.ne', max_eq_left (sub_nonneg.mpr (low a ha))]
    have zero : u x = 0 := by simp [u]
    have outsideU (a : α) (ha : a ∉ Y.erase x) : u a = 0 := by
      by_cases e : a=x
      · exact e.symm ▸ zero
      have j : a ∉ Y := fun p => ha (mem_erase.mpr ⟨e,p⟩)
      unfold u
      rw [off a j, max_eq_right (sub_nonpos.mpr (nn x)), zero_div]
    have covers (A : Finset α) (ha : A ∈ H) : 1 ≤ ∑ a ∈ A, u a := by
      have p : (∑ a ∈ A, (w a - w x)) ≤ ∑ a ∈ A, u a * d := by
        apply sum_le_sum
        intro a _
        unfold u
        rw [div_mul_cancel₀ _ dp.ne']
        exact le_max_left _ _
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul] at p
      have cap : (A.card:ℚ) ≤ k := Nat.cast_le.mpr (rank A ha)
      apply le_of_mul_le_mul_right _ dp
      unfold d at p ⊢
      linarith only [p,hit A ha,mul_le_mul_of_nonneg_right cap (nn x)]
    have mass : (∑ a ∈ Y.erase x, u a) ≤ (∑ a ∈ Y, w a) := by
      have e : (∑ a ∈ Y.erase x, u a) = ∑ a ∈ Y, u a := by
        rw [← add_sum_erase _ _ hx,zero,zero_add]
      have r : (∑ a ∈ Y, u a * d) = ∑ a ∈ Y, (w a - w x) := sum_congr rfl atY
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul] at r
      rw [e]
      apply le_of_mul_le_mul_right _ dp
      unfold d at r ⊢
      linarith only [r,mul_le_mul_of_nonneg_right many.le (nn x)]
    obtain ⟨S,v,sub,pos,out,hits,le,num⟩ := ih (Y.erase x) (erase_ssubset hx) u nu outsideU covers
    exact ⟨S,v,sub.trans (erase_subset _ _),pos,out,hits,le.trans mass,num⟩

/-- A linear-size rational cover for H itself, even when H is infinite. -/
theorem linearCover (hp : P7 H) (hr : Resiste H (3*m+1))
    (hm : 0 < m) (hk : 0 < k) (size : ∀ F ∈ H, F.card ≤ k) (rank : k ≤ 4*m) :
    ∃ (S : Finset α) (v : α → ℚ), 125*m*S.card < 124*k*k ∧
      (∀ a, 0 ≤ v a) ∧ (∀ a ∉ S, v a = 0) ∧
      (∀ A ∈ H, 1 ≤ ∑ a ∈ A, v a) ∧ 125*(m:ℚ)*(∑ a ∈ S, v a) < 124*k := by
  obtain ⟨Y,w,_,nn,off,hit,cost⟩ := finiteCover hp hr hm hk size rank
  obtain ⟨S,v,_,pos,out,hits,le,num⟩ := prune size Y w nn off hit
  have mp : 0 < (m:ℚ) := Nat.cast_pos.mpr hm
  have kp : 0 < (k:ℚ) := Nat.cast_pos.mpr hk
  have upper : 125*(m:ℚ)*(∑ a ∈ S, v a) < 124*k := by
    linarith only [cost,mul_le_mul_of_nonneg_left le mp.le]
  have count : 125*(m:ℚ)*S.card < 124*(k:ℚ)*k := by
    linarith only [mul_le_mul_of_nonneg_left num mp.le,mul_lt_mul_of_pos_right upper kp]
  exact ⟨S,v,by exact_mod_cast count,pos,out,hits,upper⟩

#print axioms prune
#print axioms linearCover
end FractionalDual.Lists
