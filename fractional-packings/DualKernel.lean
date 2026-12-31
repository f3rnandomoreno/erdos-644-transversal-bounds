import ThresholdRepresentatives

/-!
Preserve all finite rational cover budgets when the rank is bounded and
an upper bound on the fractional cost is known. The finite family is
selected only once, before the competing support sets are chosen.
-/
open Finset Cobertura
namespace FractionalDual.Representative
open Lists TraceLP
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
    {R : Finset (Finset α)} {s k m : ℕ}

theorem transfer (rep : keeps H R s) (S : Finset α) (small : S.card ≤ s)
    (v : α → ℚ) (pos : ∀ a, 0 ≤ v a) (off : ∀ a ∉ S, v a = 0)
    (good : ∀ B ∈ R, 1 ≤ ∑ a ∈ B, v a) : ∀ A ∈ H, 1 ≤ ∑ a ∈ A, v a := by
  intro A h
  have bound : (S \ A).card ≤ s := (card_le_card sdiff_subset).trans small
  have d : Disjoint A (S \ A) := disjoint_left.mpr fun _ xa x => (mem_sdiff.mp x).2 xa
  obtain ⟨B,hb,no⟩ := rep.2 _ bound ⟨A,h,d⟩
  have pin : B ∩ S ⊆ A := by
    intro x hx
    by_contra xna
    exact disjoint_left.mp no (mem_inter.mp hx).1 (mem_sdiff.mpr ⟨(mem_inter.mp hx).2,xna⟩)
  have cut : ∑ a ∈ B ∩ S, v a = ∑ a ∈ B, v a := by
    apply sum_subset inter_subset_left
    intro a ha notin
    exact off a (fun hs => notin (mem_inter.mpr ⟨ha,hs⟩))
  exact (good B hb).trans (cut.symm.trans_le (sum_le_sum_of_subset_of_nonneg pin (fun a _ _ => pos a)))

theorem affordable (rank : ∀ A ∈ H, A.card ≤ k) (rep : keeps H R s)
    {c : ℚ} (cost : (250*(m:ℚ)+1)*c ≤ 248*k)
    (sz : s = 248*k*k / (250*m+1)) (h : supported (↑R : Set (Finset α)) c) :
    supported H c := by
  obtain ⟨Y,w,nn,out,hit,low⟩ := h
  have r : ∀ A ∈ (↑R : Set (Finset α)), A.card ≤ k := fun A a => rank A (rep.1 A a)
  obtain ⟨S,v,_,pos,off,good,le,num⟩ := prune r Y w nn out hit
  have rank' : (S.card:ℚ) ≤ k*c :=
    num.trans (mul_le_mul_of_nonneg_left (le.trans low) (Nat.cast_nonneg k))
  have raw : (250*(m:ℚ)+1)*S.card ≤ 248*(k:ℚ)*k := by
    linarith only [mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_left rank' (show (0:ℚ) ≤ 250*m+1 by
        linarith only [Nat.cast_nonneg (α:=ℚ) m])]
  have small : S.card ≤ s := by
    rw [sz,Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact_mod_cast raw
  exact ⟨S,v,pos,off,transfer rep S small v pos off good,le.trans low⟩

theorem finiteOptimum (hp : P7 H) (hr : Resiste H (3*m+1)) (hm : 0 < m)
    (hk : 0 < k) (size : ∀ A ∈ H, A.card ≤ k) (rank : k ≤ 4*m) :
    ∃ R : Finset (Finset α), keeps H R (248*k*k / (250*m+1)) ∧
      R.card ≤ (k + 248*k*k / (250*m+1)).choose (248*k*k / (250*m+1)) ∧
      ∀ c : ℚ, supported (↑R : Set (Finset α)) c ↔ supported H c := by
  obtain ⟨R,rep,bound⟩ := Bollobas.compressed size (248*k*k / (250*m+1))
  refine ⟨R,rep,bound,?_⟩
  intro c
  constructor
  · intro h
    by_cases fit : (250*(m:ℚ)+1)*c ≤ 248*k
    · exact affordable size rep fit rfl h
    obtain ⟨S,v,_,nn,off,hit,le⟩ := endpoint hp hr hm hk size rank
    have pos : 0 < (250*(m:ℚ)+1) := by linarith only [Nat.cast_nonneg (α:=ℚ) m]
    exact ⟨S,v,nn,off,hit,le_of_mul_le_mul_left (le.trans (le_of_not_ge fit)) pos⟩
  · rintro ⟨S,v,nn,off,hit,le⟩
    exact ⟨S,v,nn,off,fun A a => hit A (rep.1 A a),le⟩

#print axioms transfer
#print axioms affordable
#print axioms finiteOptimum
end FractionalDual.Representative
