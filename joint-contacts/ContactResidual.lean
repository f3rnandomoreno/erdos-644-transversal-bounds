import ContactWeights

/-!
The top-weight veto is chosen once. The minimum grows by at least three
per vetoed point at mass two. This includes the case where the original
minimum was zero.
-/
open Finset Cobertura Seis Amplitud TripleCharge CoverWeights
namespace ContactWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F V Z U : Finset α} {k T z : ℕ} {R : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ}

def remaining (H : Set (Finset α)) (Z : Finset α) : Set (Finset α) :=
  {F | F ∈ H ∧ Disjoint F Z}

theorem leftOver (hr : Resiste H (T+1)) (sz : Z.card ≤ T) :
    Resiste (remaining H Z) (T-Z.card+1) := by
  intro W w
  obtain ⟨G,hg,miss⟩ := hr (Z ∪ W) ((card_union_le ..).trans_lt (by omega))
  obtain ⟨gz,gw⟩ := disjoint_union_right.mp miss
  exact ⟨G,⟨hg,gz⟩,gw⟩

theorem residual (h : Cover H V ω δ) (nn : 0 ≤ δ)
    (top : Top k V Z ω μ) (ok : Corta (remaining H Z) R) :
    3*(Z.card : ℚ) ≤ (positive ω (quad R)).card + 3*k*δ := by
  have good : Corta H R := ⟨fun i => (ok.1 i).1,ok.2⟩
  have cost (x : α) (xz : x ∈ Z) : (occ R x).card + 3 ≤ 3 := by
    have e : occ R x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact disjoint_left.mp (ok.1 i).2 (mem_occ.mp hi) xz
    simp [e]
  have pay := payment h nn good top (fun _ => 3) cost
  rw [sum_const,nsmul_eq_mul] at pay
  push_cast at pay
  linarith only [pay]

theorem growFromTwo (h : Cover H V ω δ) (nn : 0 ≤ δ)
    (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k) (pk : 0 < k)
    (tk : T ≤ k) (sz : z ≤ T) (room : k ≤ 2*(T-z)) :
    ∃ Z : Finset α, Z.card = z ∧ (∃ μ : ℚ, Top k V Z ω μ) ∧
      Resiste (remaining H Z) (T-z+1) ∧
      (∀ R, Corta (remaining H Z) R → 3*(z : ℚ) ≤ (positive ω (quad R)).card + 3*k*δ) ∧
      ∃ R, Minima (remaining H Z) R ∧ 3*(z : ℚ) ≤ (quad R).card + 3*k*δ := by
  obtain ⟨Z,cz,μ,top⟩ := select h hr un pk sz tk
  have res := leftOver (Z:=Z) hr (by omega)
  rw [cz] at res
  have pay (R : Lista α) (ok : Corta (remaining H Z) R) :
      3*(z : ℚ) ≤ (positive ω (quad R)).card + 3*k*δ := by
    have q := residual h nn top ok
    rw [cz] at q
    exact q
  obtain ⟨R,mn⟩ := Seis.existe res (fun F f => un F f.1) room
  have less : ((positive ω (quad R)).card : ℚ) ≤ (quad R).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  exact ⟨Z,cz,⟨μ,top⟩,res,pay,R,mn,(pay R mn.1).trans (add_le_add_left less _)⟩

/-- At the last universally guaranteed depth, the minimum is strictly
above the original veto budget when the excess covers the weight error. -/
theorem beyondBudget (h : Cover H V ω δ) (nn : 0 ≤ δ)
    (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (pk : 0 < k) (tk : T ≤ k) (rank : k ≤ 2*T)
    (gap : 3*(k : ℚ)+3*(k%2 : ℕ)+6*k*δ < 4*T) :
    ∃ Z : Finset α, Z.card = T-(k+1)/2 ∧
      Resiste (remaining H Z) ((k+1)/2 + 1) ∧
      (∀ R, Corta (remaining H Z) R → T < (positive ω (quad R)).card) ∧
      ∃ R, Minima (remaining H Z) R ∧ T < (quad R).card := by
  let z := T-(k+1)/2
  have sz : z ≤ T := by unfold z;omega
  have eq : T-z=(k+1)/2 := by unfold z;omega
  obtain ⟨Z,cz,_,res,pay,R,mn,m⟩ := growFromTwo h nn hr un pk tk sz (by omega)
  rw [eq] at res
  have count : 2*(z : ℚ)+k+(k%2 : ℕ)=2*T := by
    exact_mod_cast (show 2*z+k+k%2=2*T by unfold z;omega)
  have changeBound (b : ℕ) (u : 3*(z : ℚ) ≤ b+3*k*δ) : T < b :=
    by exact_mod_cast (show (T : ℚ) < b by linarith only [gap,count,u])
  exact ⟨Z,cz,res,fun S s => changeBound _ (pay S s),R,mn,changeBound _ m⟩

#print axioms residual
#print axioms growFromTwo
#print axioms beyondBudget
end ContactWeights
