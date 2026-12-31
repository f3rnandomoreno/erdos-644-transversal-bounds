import DualKernel

/-!
Preserve the integral and fractional costs and a prescribed minimizing
six-list at once. The same finite family is used in each assertion.
-/
open Finset Cobertura Seis
namespace FractionalDual.Representative
open Lists TraceLP
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {R : Finset (Finset α)} {s k m : ℕ} {L : Lista α}

omit [DecidableEq α] in
theorem exactResistance (rep : keeps H R s) (S : Finset α) (small : S.card ≤ s)
    (v : α → ℚ) (off : ∀ a ∉ S, v a = 0)
    (hit : ∀ A ∈ H, 1 ≤ ∑ a ∈ A, v a) (t : ℕ) :
    Resiste (↑R : Set (Finset α)) t ↔ Resiste H t := by
  constructor
  · intro r X hx
    obtain ⟨A,a,d⟩ := r X hx
    exact ⟨A,rep.1 A a,d⟩
  intro r X hx
  by_cases a : X.card ≤ s
  · exact rep.2 X a (r X hx)
  obtain ⟨A,h,d⟩ := r S (by omega)
  have no : ∑ x ∈ A, v x = 0 := sum_eq_zero (fun x mem => off x (disjoint_left.mp d mem))
  have g := hit A h
  rw [no] at g
  norm_num at g

theorem simultaneous (hp : P7 H) (hr : Resiste H (3*m+1))
    (hm : 0 < m) (hk : 0 < k) (size : ∀ A ∈ H, A.card ≤ k)
    (rank : k ≤ 4*m) (mn : Minima H L) :
    ∃ B : Finset (Finset α), keeps H B (248*k*k / (250*m+1)) ∧
      B.card ≤ (k + 248*k*k / (250*m+1)).choose (248*k*k / (250*m+1)) + 6 ∧
      P7 (↑B : Set (Finset α)) ∧ Minima (↑B : Set (Finset α)) L ∧
      (∀ t, Resiste (↑B : Set (Finset α)) t ↔ Resiste H t) ∧
      (∀ c, supported (↑B : Set (Finset α)) c ↔ supported H c) := by
  obtain ⟨R,rep,bound,same⟩ := finiteOptimum hp hr hm hk size rank
  obtain ⟨S,v,num,_,off,hit,_⟩ := endpoint hp hr hm hk size rank
  have small : S.card ≤ 248*k*k / (250*m+1) := by
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    exact num
  let B := R ∪ univ.image L
  have sub : ∀ A ∈ B, A ∈ H := by
    intro A a
    rcases mem_union.mp a with ar | al
    · exact rep.1 A ar
    obtain ⟨i,_,rfl⟩ := mem_image.mp al
    exact mn.1.1 i
  have ext : keeps H B (248*k*k / (250*m+1)) := by
    refine ⟨sub,?_⟩
    intro X hx w
    obtain ⟨A,a,d⟩ := rep.2 _ hx w
    exact ⟨A,mem_union_left _ a,d⟩
  refine ⟨B,ext,?_,?_,?_,exactResistance ext S small v off hit,?_⟩
  · have card : (univ.image L).card ≤ 6 := by
      exact card_image_le.trans (card_fin 6).le
    exact (card_union_le _ _).trans (Nat.add_le_add bound card)
  · intro Q q nq
    exact hp Q (fun A a => sub A (q a)) nq
  · refine ⟨⟨fun i => mem_union_right _ (mem_image_of_mem L (mem_univ i)),mn.1.2⟩,?_⟩
    intro J short
    exact mn.2 J ⟨fun i => sub _ (short.1 i),short.2⟩
  intro c
  constructor
  · rintro ⟨Y,w,pos,out,good,low⟩
    exact (same c).mp ⟨Y,w,pos,out,fun A a => good A (mem_union_left _ a),low⟩
  rintro ⟨Y,w,pos,out,good,low⟩
  exact ⟨Y,w,pos,out,fun A a => good A (sub A a),low⟩

#print axioms exactResistance
#print axioms simultaneous
end FractionalDual.Representative
