import DualEndpoint
/-!
Global optimality for bounded rank. The same trace
minimum is global among all finite rational covers. No global
optimality is attributed to the statement of Lists.endpoint itself.
-/
open Finset Cobertura
namespace FractionalDual.Review
open TraceLP Lists
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)} {k m : ℕ}

private theorem repack {c : ℚ} (rank : ∀ F ∈ H, F.card ≤ k) (cheap : c ≤ 4)
    (given : supported H c) :
    ∃ (T : Finset (Finset (Fin (4*k+1)))) (x : Vec (Fin (4*k+1))),
      lifts H T ∧ covers T x ∧ val univ x ≤ c := by
  obtain ⟨Y,w,nn,off,hit,low⟩ := given
  obtain ⟨S,u,_,pos,out,hits,le,num⟩ := prune rank Y w nn off hit
  have cap : (S.card:ℚ) ≤ 4*k := by
    linarith only [num,mul_le_mul_of_nonneg_left ((le.trans low).trans cheap)
      (Nat.cast_nonneg (α:=ℚ) k)]
  have nat : S.card ≤ 4*k := by exact_mod_cast cap
  have room : Fintype.card S ≤ Fintype.card (Fin (4*k+1)) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
  obtain ⟨T,x,lu,cov,eq⟩ := encode S u e (0 : Fin (4*k+1)) pos out hits
  exact ⟨T,x,lu,cov,eq.trans_le (le.trans low)⟩

/-- A least finite rational cover for a bounded-rank family with
one cover costing at most four, even on an infinite ground set. -/
theorem leastCover {b : ℚ} (rank : ∀ F ∈ H, F.card ≤ k) (cheap : b ≤ 4)
    (given : supported H b) :
    ∃ c : ℚ, supported H c ∧ c ≤ b ∧ ∀ d : ℚ, supported H d → c ≤ d := by
  obtain ⟨T,x,lt,cov,h⟩ := repack rank cheap given
  obtain ⟨c,realized,small⟩ := finiteMinimum (H:=H) (ι:=Fin (4*k+1)) ⟨T,x,lt,cov⟩
  have cb := (small T x lt cov).trans h
  refine ⟨c,realized,cb,?_⟩
  intro d cost
  rcases le_total b d with large | low
  · exact cb.trans large
  obtain ⟨U,u,lu,cv,eff⟩ := repack rank (low.trans cheap) cost
  exact (small U u lu cv).trans eff

/-- Both endpoint bounds and optimality for every rational
competitor of finite support. -/
theorem optimalEndpoint (hp : P7 H) (hr : Resiste H (3*m+1))
    (hm : 0 < m) (hk : 0 < k) (size : ∀ F ∈ H, F.card ≤ k) (rank : k ≤ 4*m) :
    ∃ (S : Finset α) (v : α → ℚ), (250*m+1)*S.card ≤ 248*k*k ∧
      (∀ a, 0 ≤ v a) ∧ (∀ a ∉ S, v a = 0) ∧ (∀ A ∈ H, 1 ≤ ∑ a ∈ A, v a) ∧
      (250*(m:ℚ)+1)*(∑ a ∈ S, v a) ≤ 248*k ∧
      ∀ d : ℚ, supported H d → (∑ a ∈ S, v a) ≤ d := by
  obtain ⟨Y,w,_,nn,off,hit,upper⟩ := endpoint hp hr hm hk size rank
  have mn : (0:ℚ) < 250*m+1 := by linarith only [Nat.cast_nonneg (α:=ℚ) m]
  have cheap : (∑ a ∈ Y, w a) ≤ 4 := by
    apply le_of_mul_le_mul_left _ mn
    have r : (k:ℚ) ≤ 4*m := by exact_mod_cast rank
    linarith only [upper,r,Nat.cast_nonneg (α:=ℚ) m]
  obtain ⟨c,⟨U,u,nu,ou,hu,low⟩,cb,best⟩ :=
    leastCover size cheap ⟨Y,w,nn,off,hit,le_rfl⟩
  obtain ⟨S,v,_,pos,out,hits,le,num⟩ := prune size U u nu ou hu
  have vc := le.trans low
  have price := (mul_le_mul_of_nonneg_left (vc.trans cb) mn.le).trans upper
  have count : (250*(m:ℚ)+1)*S.card ≤ 248*(k:ℚ)*k := by
    linarith only [mul_le_mul_of_nonneg_left num mn.le,
      mul_le_mul_of_nonneg_right price (Nat.cast_nonneg (α:=ℚ) k)]
  exact ⟨S,v,by exact_mod_cast count,pos,out,hits,price,fun d h => vc.trans (best d h)⟩

#print axioms leastCover
#print axioms optimalEndpoint
end FractionalDual.Review
