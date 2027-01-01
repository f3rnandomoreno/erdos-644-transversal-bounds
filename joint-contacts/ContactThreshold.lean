import ContactAny

/-!
Weight-independent exclusion tests. At the final depth at which the
six-list is automatically available, keeping the residual minimum at
most the original budget already costs a linear positive margin on M.
-/
open Finset Cobertura Seis Amplitud TripleCharge CoverWeights Positive
namespace ContactWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F V Z U P Q I J : Finset α} {k T z d m a b w : ℕ}
variable {ω : α → ℚ} {δ μ : ℚ}

def persists (H : Set (Finset α)) (z w : ℕ) : Prop :=
  ∀ Z : Finset α, Z.card = z → ∃ R : Lista α,
    Corta (remaining H Z) R ∧ (quad R).card ≤ w

theorem residualCertificate (h : Cover H V ω δ) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (pk : 0 < k) (tk : T ≤ k)
    (zt : z ≤ T) (small : w ≤ 3*z) (fail : persists H z w) :
    3*(z : ℚ) ≤ w + 3*k*δ := by
  obtain ⟨Z,cz,μ,top⟩ := select h hr un pk zt tk
  obtain ⟨R,ok,cap⟩ := fail Z cz
  have good : Corta H R := ⟨fun i => (ok.1 i).1,ok.2⟩
  have cost (x : α) (xz : x ∈ Z) : (occ R x).card + 3 ≤ 3 := by
    have e : occ R x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact disjoint_left.mp (ok.1 i).2 (mem_occ.mp hi) xz
    simp [e]
  have pay := weighted h good top (fun _ => 3) cost
  rw [sum_const,nsmul_eq_mul,cz] at pay
  push_cast at pay
  have le : ((positive ω (quad R)).card : ℚ) ≤ w :=
    Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans cap)
  have size : (w : ℚ) ≤ 3*z := by exact_mod_cast small
  have a := mul_le_mul_of_nonneg_left le top.pos.le
  have x : μ * (3*(z : ℚ)-w) ≤ 3*δ := by linarith only [pay,a]
  have p := mul_le_mul_of_nonneg_right top.big (sub_nonneg.mpr size)
  linarith only [p,mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℚ) k)]

theorem finalDepth (h : Cover H V ω δ) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (pk : 0 < k) (tk : T ≤ k)
    (margin : 3*k+3*(k%2) ≤ 4*T)
    (fail : persists H (T-(k+1)/2) T) :
    4*(T : ℚ) ≤ 3*k+3*(k%2 : ℕ)+6*k*δ := by
  let z := T-(k+1)/2
  have exactZ : 2*z+k+k%2=2*T := by unfold z;omega
  have small : T ≤ 3*z := by omega
  have pay := residualCertificate h hr un pk tk (by unfold z;omega : z ≤ T) small fail
  have count : 2*(z : ℚ)+k+(k%2 : ℕ)=2*T := by
    exact_mod_cast (show 2*z+k+k%2=2*T by unfold z;omega)
  linarith only [pay,count]

/-- At the same top set every pair of triple double-sets avoiding that
set has many common points on positive support. The anchors are arbitrary. -/
theorem arbitraryAnchors (h : Cover H V ω δ) (nn : 0 ≤ δ)
    (top : Top k V Z ω μ) (hp : P ∈ doublesOf H A) (hq : Q ∈ doublesOf H D)
    (pz : Disjoint P Z) (qz : Disjoint Q Z) :
    (Z.card : ℚ) ≤ (positive ω (P ∩ Q)).card + 3*k*δ := by
  have cost := doubleCost h hp hq top.sub pz qz
  have pv : P ⊆ V := by
    obtain ⟨ha,B,hb,C,hc,_,rfl⟩ := hp
    exact union_subset (inter_subset_left.trans (h.inside A ha))
      (inter_subset_right.trans (h.inside C hc))
  have sub : positive ω (P ∩ Q) ⊆ V \ Z := by
    intro x hx
    have xp := (mem_inter.mp (mem_filter.mp hx).1).1
    exact mem_sdiff.mpr ⟨pv xp,disjoint_left.mp pz xp⟩
  have cap := mass_le (A:=positive ω (P ∩ Q)) (ω:=ω) (μ:=μ) (fun x hx => top.low x (sub hx))
  have floor := sum_le_sum (f:=fun _ => μ) top.high
  rw [sum_const,nsmul_eq_mul] at floor
  let u := ((positive ω (P ∩ Q)).card : ℚ)
  change (Z.card : ℚ) ≤ u + _
  rcases le_total (Z.card : ℚ) u with a|a
  · have := mul_nonneg (Nat.cast_nonneg (α:=ℚ) k) nn
    linarith only [this,a]
  have p := mul_le_mul_of_nonneg_right top.big (sub_nonneg.mpr a)
  have q : μ * ((Z.card : ℚ)-u) ≤ 3*δ := by
    unfold u
    linarith only [cap,floor,cost]
  linarith only [p,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℚ) k)]

theorem universalLayers (h : Cover H V ω δ) (nn : 0 ≤ δ)
    (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k) (pk : 0 < k) (tk : T ≤ k)
    (zt : z ≤ T) :
    ∃ Z : Finset α, Z.card = z ∧ ∀ I J S : Finset α,
      Z ⊆ I → Z ⊆ J → S ⊆ I ∪ J → ∀ a b : ℕ, k+I.card+a ≤ 2*T → k+J.card+b ≤ 2*T →
      (∀ A ∈ H, Resiste (layer H k T S I A) (a+1) ∧ Resiste (layer H k T S J A) (b+1)) ∧
      ∀ A D P Q, P ∈ layer H k T S I A → Q ∈ layer H k T S J D →
        (z : ℚ) ≤ (positive ω (P ∩ Q)).card + 3*k*δ := by
  obtain ⟨Z,cz,μ,top⟩ := select h hr un pk zt tk
  refine ⟨Z,cz,?_⟩
  intro I J S zi zj part a b ca cb
  refine ⟨fun A ha => ⟨layerResist hr un tk ca ha,layerResist hr un tk cb ha⟩,?_⟩
  intro A D P Q hP hQ
  obtain ⟨U,hu,ui,rfl⟩ := hP
  obtain ⟨W,hw,wj,rfl⟩ := hQ
  have eq : (U \ S) ∩ (W \ S) = U ∩ W := by
    ext x
    simp only [mem_sdiff,mem_inter]
    refine ⟨fun ⟨⟨a,_⟩,b,_⟩ => ⟨a,b⟩,?_⟩
    rintro ⟨xu,xw⟩
    have no : x ∉ S := fun xs => (mem_union.mp (part xs)).elim
      (disjoint_left.mp ui xu) (disjoint_left.mp wj xw)
    exact ⟨⟨xu,no⟩,xw,no⟩
  rw [eq,← cz]
  exact arbitraryAnchors h nn top hu.1 hw.1 (ui.mono_right zi) (wj.mono_right zj)

#print axioms residualCertificate
#print axioms finalDepth
#print axioms arbitraryAnchors
#print axioms universalLayers
end ContactWeights
