import ProjectionLift
open Finset
namespace ExteriorReview

variable {k T t L C v n e i h c r l R b : ℕ}

theorem four_budget
    (len : n = l + R + t) (loss : R ≤ C+e) (base : l+e=k)
    (price : k+41*C+40*e ≤ 4*t)
    (blo : k+C+4*(C+e) ≤ 4*b+4) (bhi : 4*b ≤ k+C+4*(C+e))
    (depth : 2*k+C+2*e+i ≤ l+2*T) (gap : l+2*R ≤ t+i)
    (margin : 4*T = 3*k+L) (small : 2*L+5*C+1 ≤ k) (suff : 4*e+C < L+1) :
    Criterion n l R i := by
  have large : 2*R+b+i ≤ l+R := by omega
  have m : b+10*R ≤ t+R := by omega
  have rb : R ≤ b := by omega
  have bi : l+R+4*R ≤ 4*b+4 := by omega
  have me : n-l-b + b + l = n := by omega
  have de : l+R-b-i + b + i = l+R := by omega
  exact ⟨by omega, by omega, b, n-l-b, l+R-b-i, rb, by omega, me, de, by omega,
    sufficient bi (by omega) (by omega) (by omega) rb⟩

theorem upper_price (margin : 4*T = 3*k+L) (loss : C < L) (allowance : 4*e+C ≤ L)
    (room : v+2*C+T ≤ k ∧ 4*v+31*C+9*L ≤ 2*k) :
    v+2*C+T ≤ k ∧ 2*L+5*C+1 ≤ k ∧ k+41*C+40*e ≤ 4*(T-v) := by omega

theorem boundary_space (margin : 4*T = 3*k+L) (surplus : 2 ≤ L)
    (allowance : 4*e+C ≤ L) (room : v+2*C+T ≤ k)
    (small : 2*L+5*C+1 ≤ k) :
    2*k+C+2*e+endpoint k T C e ≤ k-e+2*T ∧
    k-e+2*(C+e) ≤ T-v+endpoint k T C e := by
  unfold endpoint unitLoss
  split <;> omega

theorem sizes (cost : v ≤ T) (small : e ≤ k)
    (size : k-e + (T-v) ≤ n) (cap : n ≤ k+(T-v)+C) :
    n = k-e + (n-(k-e)-(T-v)) + (T-v) ∧ n-(k-e)-(T-v) ≤ C+e := by omega

theorem endpoint_range (margin : 4*T = 3*k+L) (surplus : 2 ≤ L)
    (loss : C < L) (allowance : e = (L-C)/4)
    (size : k-e + (T-v) ≤ n) (cap : n ≤ k+(T-v)+C)
    (room : v+2*C+T ≤ k ∧ 4*v+31*C+9*L ≤ 2*k) :
    Criterion n (k-e) (n - (k-e) - (T-v)) (endpoint k T C e) := by
  have ce : 4*e+C ≤ L := by omega
  obtain ⟨cost, small, price⟩ := upper_price margin loss ce room
  clear room allowance
  obtain ⟨depth, gap⟩ := boundary_space margin surplus ce cost small
  have ek : e ≤ k := by omega
  obtain ⟨len, rc⟩ := sizes (show v ≤ T by omega) ek size cap
  let b := C+e+(k+C+3)/4-1
  have blo : k+C+4*(C+e) ≤ 4*b+4 := by unfold b; omega
  have bhi : 4*b ≤ k+C+4*(C+e) := by unfold b; omega
  exact four_budget len rc (Nat.sub_add_cancel ek) price blo bhi depth
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 rc) _) gap)
    margin small (by omega)

#print axioms endpoint_range
end ExteriorReview
