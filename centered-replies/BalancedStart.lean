import Pressure

/-!
Arbitrary allocation of the first matching after seeing the first
reply. Research directed by Fernando Moreno Ruiz.
-/
namespace BalancedStart
/- Round the two matching sizes together, prescribing the parity of their sum. -/
set_option maxHeartbeats 1300000 in
theorem parity {k n X Y : ℕ} (xk : k ≤ X) (yk : k ≤ Y) (ne : 0 < n) :
    ∃ x y a : ℕ, 2*a+k=n+x+y ∧ k ≤ 2*x+1 ∧ k ≤ 2*y+1 ∧
      2*x+2*y ≤ X+Y+2 ∧ X+Y ≤ 2*x+2*y+2 ∧
      2*x+Y ≤ X+2*y+2 ∧ X+2*y ≤ 2*x+Y+2 := by
  let i := X/2
  let j := Y/2
  have xi : 2*i ≤ X ∧ X ≤ 2*i+1 := by unfold i; omega
  have yj : 2*j ≤ Y ∧ Y ≤ 2*j+1 := by unfold j; omega
  clear_value i j
  by_cases even : (n+i+j-k)%2 = 0
  · exact ⟨i,j,(n+i+j-k)/2,by lia⟩
  by_cases ex : 2*i=X ∧ 2*j<Y
  · exact ⟨i,j+1,(n+i+j+1-k)/2,by lia⟩
  exact ⟨i+1,j,(n+i+j+1-k)/2,by lia⟩

set_option maxHeartbeats 2000000 in
theorem rounded {k T t w n z v p : ℕ}
    (rank : T ≤ k) (gap : 3*k+2*t+2*w+1 ≤ 4*T)
    (width : p≤w) (edge : v≤w)
    (fixed : k+z+v=T+n)
    (room : 2*k+2*w+p+2*t+1 ≤ 2*T+2*z+v)
    (hi : 2*n ≤ k+p+v) :
    ∃ a0 a1 a2 a3 c2 c3 : ℕ, a0+a1=n ∧ a0+a1+a2+a3=k ∧
      a2+a3+z+v ≤ T ∧ a0+a2+c2 ≤ T ∧ a1+a3+c2+(w-v) ≤ T ∧
      a0+a3+c3+p ≤ T ∧ a1+a2+c3+w ≤ T ∧ T+t ≤ z+c2+c3 := by
  have wn : w<n := by lia
  obtain ⟨x,y,a0,sum,xl,yl,r1,r2,r3,r4⟩ :=
    parity (k:=k) (n:=n) (X:=k+w-v) (Y:=k+w-p) (by lia) (by lia) (by lia)
  have work : ∃ a1 a2 a3 : ℕ, a0+a1=n ∧ a0+a1+a2+a3=k ∧ a0+a2=x ∧ a0+a3=y := by
    refine ⟨n-a0,x-a0,k+a0-(n+x),?_⟩
    lia
  obtain ⟨a1,a2,a3,fst,all,eq1,eq2⟩ := work
  have c2 : x ≤ T ∧ a1+a3+(w-v) ≤ T := by lia
  have c3 : y+p ≤ T ∧ a1+a2+w ≤ T := by lia
  refine ⟨a0,a1,a2,a3,T-max x (a1+a3+(w-v)),T-max (y+p) (a1+a2+w),?_⟩
  lia


set_option maxHeartbeats 600000 in
theorem fit {k T t w u z p e : ℕ} (rank : T ≤ k)
    (gap : 3*k+2*t+2*w+1+e ≤ 4*T) (width : p≤w)
    (total : u+z=T+t+p) (lo : k+p ≤ 2*u+e)
    (hi : 2*u ≤ k+p+w+2*t+e) (pos : 0 < w+e) :
    ∃ a0 a1 a2 a3 z' v c2 c3 : ℕ,
    v≤w ∧ a0+a1≤u ∧ z'≤z ∧ a0+a1+a2+a3=k ∧
    a2+a3+z'+v ≤ T ∧ a0+a2+c2 ≤ T ∧ a1+a3+c2+(w-v) ≤ T ∧
    a0+a3+c3+p ≤ T ∧ a1+a2+c3+w ≤ T ∧ T+t ≤ z'+c2+c3 := by
  let n := min u ((k+p+w)/2)
  let m := min n (k+z+w-T)
  let z' := min z (min (T+m-k) (T+p-m))
  let v := T+m-(k+z')
  have ready : m≤u ∧ z'≤z ∧ v≤w ∧ k+z'+v=T+m ∧
      2*k+2*w+p+2*t+1 ≤ 2*T+2*z'+v ∧ 2*m ≤ k+p+v := by
    unfold v z' m n
    omega
  obtain ⟨nm,zm,vw,fixed,room,h⟩ := ready
  obtain ⟨a0,a1,a2,a3,c2,c3,sz,rest⟩ :=
    rounded rank (by omega : 3*k+2*t+2*w+1 ≤ 4*T) width vw fixed room h
  exact ⟨a0,a1,a2,a3,z',v,c2,c3,vw,sz.le.trans nm,zm,rest⟩

#print axioms parity
#print axioms fit
end BalancedStart
