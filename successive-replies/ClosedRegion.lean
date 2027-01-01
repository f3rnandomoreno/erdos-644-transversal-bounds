import ClosedAcross

/-!
For any common region retaining T-e points of every row, choose
one more veto before all compatible frames. At fractional cost two
and zero six-row minimum one can use the entire positive support.
The interface here needs only cardinalities.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock.Closed
open Finset Cobertura Seis Escape CrossTraces FocusBridge
open Contact (avoiding)
variable {α : Type*} [DecidableEq α] {H M : Set (Finset α)}
variable {r h b N c w k T q j e : ℕ} {L E D S F X W : Finset α} {K : Frame α}

theorem keep (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (fx : Fixed H D S K k T q)
    (f : F ∈ avoiding H S) (trace : T ≤ (F ∩ L).card+e)
    (room : 24*(e+w) ≤ k) (cut : (F ∩ L ∩ side K D ∩ W).card ≤ w) :
    k/12+1 ≤ (F ∩ ((L ∩ side K D) \ W)).card := by
  have kd := fx.last
  subst D
  have small := fx.joint.2.2.2.2.2.2.1
  have payF := pay hp hr fx.joint.1 fx.joint.2.1 f.1 (fx.full.layer.live_input F f)
  have size := un _ f.1
  let A := F ∩ L
  let B := F ∩ side K K.d
  have inside : A ∪ B ⊆ F := union_subset inter_subset_left inter_subset_left
  have limit := card_le_card inside
  have count := card_union_add_card_inter A B
  have both : A ∩ B = F ∩ L ∩ side K K.d := by
    ext x
    simp only [A,B,mem_inter]
    tauto
  rw [both] at count
  have len := card_sdiff_add_card_inter (F ∩ L ∩ side K K.d) W
  have eq : (F ∩ L ∩ side K K.d) \ W = F ∩ ((L ∩ side K K.d) \ W) := by
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [eq] at len
  unfold A B at count limit
  omega

theorem region (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (sub : M ⊆ avoiding H S)
    (size : L.card ≤ 2*k) (trace : ∀ F ∈ M, T ≤ (F ∩ L).card+e)
    (room : 24*(e+w) ≤ k) (B : ℕ) :
    ∃ X : Finset α, X.card + 16*(B%31) ≤ 79*B ∧
    ∀ F ∈ Replies M X, ∀ K : Frame α, Fixed H D S K k T q →
    ∀ W : Finset α, (F ∩ L ∩ side K D ∩ W).card ≤ w →
    ∀ s t : ℕ, s+31*t ≤ B →
      Next (Replies M X) (Heavy ((L ∩ side K D) \ W) (k/31248)) s t F := by
  have mass : 2*L.card + loss (k/31248) (63+1) < (63+1)*(k/12+1) := by
    rw [loss_eq,show loss 1 (63+1)=41664 by decide]
    omega
  obtain ⟨X,x,z⟩ := choose M (p:=exactPrice 31 B) (ok:=fun s t => s+31*t ≤ B)
    (fun i _ s t => exactStep i B s t 31 (by decide)) mass
  refine ⟨X,by have := full63 B; omega,?_⟩
  intro F f K fx W cut s t st
  have amount := keep hp hr un rank fx (sub f.1) (trace F f.1) room cut
  exact z F f _ (sdiff_subset.trans inter_subset_left) amount s t st

#print axioms keep
#print axioms region
end Lock.Closed
