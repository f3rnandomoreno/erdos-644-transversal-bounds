import Pressure

/-!
Numerical allocation for one prescribed pair and three replies avoiding
its intersection. The second and third matchings are chosen only after
the first reply is known. Research directed by Fernando Moreno Ruiz.
-/
namespace StarBudget

private theorem round {k T t w u a b p vq vs u2 u3 : ℕ} (rank : T ≤ k)
    (gap : 3*k+2*t+3*w+3 ≤ 4*T)
    (first : k+w ≤ 2*u ∧ 2*u ≤ k+w+1) (holes : a+b=p) (width : p≤w)
    (q : vq ≤ w) (s : vs ≤ w) (v : vq+vs+b=w+a)
    (r2 : 2*u2+vs ≤ k+w ∧ k+w ≤ 2*u2+vs+1)
    (r3 : 2*u3+vq ≤ k+w ∧ k+w ≤ 2*u3+vq+1) :
    ∃ a0 a1 a2 a3 : ℕ,
    k ≤ T+a0 ∧ a0+a1=u+a ∧ a0+a1+a2+a3=k ∧
    a0+a2=u2 ∧ u3 ≤ a0+a3 ∧ a0+a3 ≤ u3+1 := by
  let a0 := (u+a+u2+u3+1-k)/2
  have f : u+a+u2+u3 ≤ 2*a0+k ∧ 2*a0+k ≤ u+a+u2+u3+1 := by unfold a0; lia
  clear_value a0
  refine ⟨a0,u+a-a0,u2-a0,k+a0-(u+a+u2),?_⟩
  lia

set_option maxHeartbeats 450000 in
private theorem enough {k T t w u a b p vq vs a0 a1 a2 a3 : ℕ}
    (rank : T ≤ k) (gap : 3*k+2*t+3*w+3 ≤ 4*T)
    (first : k+w ≤ 2*u ∧ 2*u ≤ k+w+1) (holes : a+b=p) (width : p≤w)
    (q : vq ≤ w) (s : vs ≤ w) (v : vq+vs+b=w+a)
    (ca : a0+a1=u+a) (sum : a0+a1+a2+a3=k)
    (r2 : 2*(a0+a2)+vs ≤ k+w ∧ k+w ≤ 2*(a0+a2)+vs+1)
    (r3 : 2*(a0+a3)+vq ≤ k+w+2 ∧ k+w ≤ 2*(a0+a3)+vq+1) :
    ∃ c2 c3 : ℕ, a2+a3+(T-u+b)+vq+vs ≤ T ∧
    a0+a2+c2 ≤ T ∧ a1+a3+c2+(w-vs) ≤ T ∧
    a0+a3+c3+p ≤ T ∧ a1+a2+c3+p+(w-vq) ≤ T ∧
    T+t ≤ (T-u+b)+c2+c3 := by
  have m : 2*u+2*(a1+a3+w)+2*(a0+a3+p)+2*t ≤ 4*T+2*b+2*vs := by lia
  have n : 2*u+2*(a1+a3+w)+2*(a1+a2+p+w)+2*t ≤ 4*T+2*b+2*vs+2*vq := by lia
  refine ⟨T+vs-(a1+a3+w),min (T-(a0+a3+p)) (T+vq-(a1+a2+p+w)),?_⟩
  lia

theorem fit {k T t w u a b p : ℕ} (rank : T ≤ k)
    (gap : 3*k+2*t+3*w+3 ≤ 4*T) (first : u=(k+w+1)/2) (holes : a+b=p) (width : p≤w) :
    ∃ a0 a1 a2 a3 vq vs c2 c3 : ℕ,
    k ≤ T+a0 ∧ a0+a1=u+a ∧ a0+a1+a2+a3=k ∧
    vq ≤ w ∧ vs ≤ w ∧ a2+a3+(T-u+b)+vq+vs ≤ T ∧
    a0+a2+c2 ≤ T ∧ a1+a3+c2+(w-vs) ≤ T ∧
    a0+a3+c3+p ≤ T ∧ a1+a2+c3+p+(w-vq) ≤ T ∧
    T+t ≤ (T-u+b)+c2+c3 := by
  let vq := min w (w+a-b)
  let vs := w+a-b-vq
  have v : vq ≤ w ∧ vs ≤ w ∧ vq+vs+b=w+a := by unfold vs vq; lia
  let u2 := (k+w-vs)/2
  let u3 := (k+w-vq)/2
  have first' : k+w ≤ 2*u ∧ 2*u ≤ k+w+1 := by lia
  have r2 : 2*u2+vs ≤ k+w ∧ k+w ≤ 2*u2+vs+1 := by unfold u2; lia
  have r3 : 2*u3+vq ≤ k+w ∧ k+w ≤ 2*u3+vq+1 := by unfold u3; lia
  obtain ⟨a0,a1,a2,a3,zero,ca,sum,eq,lo,hi⟩ :=
    round rank gap first' holes width v.1 v.2.1 v.2.2 r2 r3
  obtain ⟨c2,c3,all⟩ :=
    enough rank gap first' holes width v.1 v.2.1 v.2.2 ca sum (by lia) (by lia)
  exact ⟨a0,a1,a2,a3,vq,vs,c2,c3,zero,ca,sum,v.1,v.2.1,all⟩

#print axioms fit
end StarBudget
