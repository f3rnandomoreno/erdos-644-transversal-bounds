import DualPrune

/-!
Arbitrarily close finite covers with the integral support estimate.
The parameter R is a positive integer reciprocal precision.
-/
open Finset Cobertura
namespace FractionalDual.Lists
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)} {k m : ℕ}

private theorem precision {D N m k c r : ℚ} (dp : 0 < D) (mp : 0 ≤ m) (rp : 0 ≤ r)
    (formula : D = N*(250*m+1)-248*k)
    (cost : c*D ≤ N*(248*k)) (room : r*(248*k)^2 < D) :
    r*(250*m+1)*c < r*(248*k)+1 := by
  apply lt_of_mul_lt_mul_right _ dp.le
  have t := mul_le_mul_of_nonneg_left cost
    (mul_nonneg rp (show 0 ≤ 250*m+1 by linarith only [mp]))
  have s := congrArg (fun z => r*(248*k)*z) formula
  linarith only [t,s,room]

/-- A common support bound at every requested precision. The weight
bound is a strict approximation to the endpoint (250m+1)c ≤ 248k. -/
theorem nearCover (hp : P7 H) (hr : Resiste H (3*m+1))
    (hm : 0 < m) (hk : 0 < k) (size : ∀ F ∈ H, F.card ≤ k) (rank : k ≤ 4*m)
    (R : ℕ) :
    ∃ (S : Finset α) (v : α → ℚ), (250*m+1)*S.card ≤ 248*k*k ∧
      (∀ a, 0 ≤ v a) ∧ (∀ a ∉ S, v a = 0) ∧ (∀ A ∈ H, 1 ≤ ∑ a ∈ A, v a) ∧
      125*(m:ℚ)*(∑ a ∈ S, v a) < 124*k ∧
      (R:ℚ)*(250*m+1)*(∑ a ∈ S, v a) < R*(248*(k:ℚ))+1 := by
  let N := 248*k+1+(R+k)*(248*k)^2
  obtain ⟨G,V,card,mem,high⟩ := common hp hr hm size rank (N:=N) (by unfold N; omega)
  let D : ℚ := N*((250:ℚ)*m+1)-248*k
  have mp : 0 < (m:ℚ) := Nat.cast_pos.mpr hm
  have kp : 0 < (k:ℚ) := Nat.cast_pos.mpr hk
  have np : 248*(k:ℚ) < N := by
    have e : 248*k < N := by unfold N; omega
    exact_mod_cast e
  have nm := mul_nonneg (Nat.cast_nonneg (α:=ℚ) N) mp.le
  have tall : 250*(m:ℚ)*N < D := by unfold D; linarith only [np]
  have dp : 0 < D := by linarith only [tall,nm]
  have room : ((R:ℚ)+k)*(248*(k:ℚ))^2 < D := by
    have e : 248*(k:ℚ)+((R:ℚ)+k)*(248*(k:ℚ))^2 < N := by
      have g : 248*k+(R+k)*(248*k)^2 < N := by unfold N; omega
      exact_mod_cast g
    unfold D
    linarith only [nm,e]
  let w := weight G V (248/D)
  have nn (a : α) : 0 ≤ w a := by
    apply mul_nonneg _ (div_nonneg (by norm_num) dp.le)
    exact sum_nonneg (fun j _ => by unfold inc; split <;> norm_num)
  have hit (A : Finset α) (ha : A ∈ H) : 1 ≤ ∑ a ∈ A, w a := by
    unfold w
    rw [measure, ← mul_div_assoc,le_div_iff₀ dp,one_mul]
    have h : (N:ℚ)*(250*m+1) ≤ 248*((score G V A:ℚ)+k) := by exact_mod_cast high A ha
    unfold D
    linarith only [h]
  obtain ⟨S,v,_,pos,out,hits,le,num⟩ := prune size _ w nn (outside G V _) hit
  let c := ∑ a ∈ S, v a
  have cap := (capacity G V (fun j => size _ (mem j))).2
  have small : (score G V (V.biUnion G):ℚ) ≤ N*(k:ℚ) := by
    have e := cap.trans (Nat.mul_le_mul_right k (show V.card ≤ N by omega))
    exact_mod_cast e
  have cost : c*D ≤ N*(248*(k:ℚ)) := by
    unfold w at le
    rw [measure,← mul_div_assoc,le_div_iff₀ dp] at le
    unfold c
    linarith only [le,small]
  have upper : 125*(m:ℚ)*c < 124*k := by
    apply lt_of_mul_lt_mul_right _ dp.le
    linarith only [mul_le_mul_of_nonneg_left cost mp.le,mul_lt_mul_of_pos_left tall kp]
  have rp : 0 ≤ (R:ℚ) := Nat.cast_nonneg _
  have aux1 := precision dp mp.le kp.le (rfl : D = _) cost
    (by linarith only [room,mul_nonneg rp (sq_nonneg (248*(k:ℚ)))])
  have aux2 := precision dp mp.le rp (rfl : D = _) cost
    (by linarith only [room,mul_nonneg kp.le (sq_nonneg (248*(k:ℚ)))])
  have count : (250*(m:ℚ)+1)*S.card < 248*(k:ℚ)*k+1 := by
    unfold c at aux1
    linarith only [aux1,num,mul_le_mul_of_nonneg_left num mp.le]
  have ne : (250*m+1)*S.card < 248*k*k+1 := by exact_mod_cast count
  exact ⟨S,v,by omega,pos,out,hits,upper,aux2⟩

#print axioms nearCover
end FractionalDual.Lists
