import ClosedPrices

/-!
For a fixed frame one additional veto secures every adaptive target
and all divisions, with both later rows still missing that veto.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock.Closed
open Finset Cobertura Seis Escape CrossTraces FocusBridge
open Contact (avoiding)
variable {α : Type*} [DecidableEq α] {H M : Set (Finset α)}
variable {r h b N c w k T q j : ℕ} {L E D S F : Finset α} {K : Frame α}

def exactPrice (d B i : ℕ) := B + (i-d)*(B/d)

theorem exactStep (i B s t d : ℕ) (pos : 0 < d) (cost : s+d*t ≤ B) :
    s+i*t ≤ exactPrice d B i := by
  unfold exactPrice
  by_cases le : i ≤ d
  · have := Nat.mul_le_mul_right t le
    omega
  · have cap : t ≤ B/d := (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; omega)
    have pay := Nat.mul_le_mul_left (i-d) cap
    have same := Nat.add_mul d (i-d) t
    rw [show d+(i-d)=i by omega] at same
    omega

theorem exactTotal (d B n : ℕ) :
    total (exactPrice d B) n = n*B + total (fun i => i-d) n * (B/d) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,Nat.succ_mul n B,Nat.add_mul,ih]
    unfold exactPrice
    omega

theorem full31 (B : ℕ) :
    total (exactPrice 15 B) 31 + 8*(B%15) = 39*B := by
  rw [exactTotal,show total (fun i => i-15) 31=120 by decide]
  omega

theorem full63 (B : ℕ) :
    total (exactPrice 31 B) 63 + 16*(B%31) = 79*B := by
  rw [exactTotal,show total (fun i => i-31) 63=496 by decide]
  omega

theorem allDivisions (M : Set (Finset α)) (B : ℕ)
    (mass : 2*L.card + 4960*b < 32*h) :
    ∃ X : Finset α, X.card + 8*(B%15) ≤ 39*B ∧
      Stable (Replies M X) L h b (fun s t => s+15*t ≤ B) := by
  obtain ⟨X,x,z⟩ := choose M (N:=31) (L:=L) (h:=h) (b:=b) (p:=exactPrice 15 B)
    (ok:=fun s t => s+15*t ≤ B) (fun i _ s t => exactStep i B s t 15 (by decide))
    (by rw [loss_eq,show loss 1 (31+1)=4960 by decide]; omega)
  exact ⟨X,by have := full31 B; omega,z⟩

theorem paid (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (fx : Fixed H D S K k T q)
    (sub : M ⊆ avoiding H S) (B : ℕ) :
    ∃ X : Finset α, X.card + 8*(B%15) ≤ 39*B ∧
      ∀ F ∈ Replies M X, ∀ W : Finset α, 4*(F ∩ side K D ∩ W).card ≤ k →
      ∀ s t : ℕ, s+15*t ≤ B →
        Next (Replies M X) (Heavy (side K D \ W) (k/15000)) s t F := by
  have kd := fx.last
  subst D
  let L := side K K.d
  let h := (2*T+2-(cut K K.d).card)/2-k/4
  have small := fx.joint.2.2.2.2.2.2.1
  have sup := supportBound hp hr un rank fx.joint.1 fx.joint.2.1
  have eq : L.card + (cut K K.d).card=(live K).card :=
    card_sdiff_add_card_inter (live K) K.d
  have mass : 2*L.card + 4960*(k/15000) < 32*h := by
    unfold h
    omega
  obtain ⟨X,x,z⟩ := allDivisions M B mass
  refine ⟨X,x,?_⟩
  intro F f W w s t st
  have ff := sub f.1
  have ok := fx.full.layer.live_input F ff
  have h1 : 2*T < 2*(F ∩ L).card + (cut K K.d).card :=
    pay hp hr fx.joint.1 fx.joint.2.1 ff.1 ok
  have len := card_sdiff_add_card_inter (F ∩ L) W
  have same : (F ∩ L) \ W = F ∩ (L \ W) := by
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [same] at len
  change 4*(F ∩ L ∩ W).card ≤ k at w
  exact z F f (L \ W) sdiff_subset (by unfold h; omega) s t st

#print axioms exactStep
#print axioms exactTotal
#print axioms full31
#print axioms full63
#print axioms allDivisions
#print axioms paid
end Lock.Closed
