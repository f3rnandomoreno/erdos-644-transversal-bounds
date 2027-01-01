import ContactFour

/-!
Resistance survives the overlap. For fixed z the anchor and its heavy
set work for every split of the remaining budget and every partition.
The obstruction does not quantify over weights or six-row minima.
-/
open Finset Cobertura Seis Amplitud TripleCharge CoverWeights Positive
namespace ContactWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F V Z U P Q I J : Finset α} {k T z d m a b w : ℕ}
variable {ω : α → ℚ} {δ : ℚ}

theorem partition (ka : A.card = k) (za : Z ⊆ A)
    (rk : k=4*d+m) (sum : a+b+Z.card=m) :
    ∃ I J : Finset α, I ∪ J = A ∧ I ∩ J = Z ∧
      I.card = 2*d+b+Z.card ∧ J.card = 2*d+a+Z.card := by
  obtain ⟨L,sub,sz⟩ := exists_subset_card_eq (s:=A \ Z) (n:=2*d+b)
    (by rw [card_sdiff_of_subset za,ka];omega)
  have la := sub.trans sdiff_subset
  have zl := sdiff_disjoint.symm.mono_right sub
  refine ⟨Z ∪ L,A \ L,?_,?_,?_,?_⟩
  · rw [union_assoc,union_sdiff_of_subset la,union_eq_right.mpr za]
  · ext x
    have zaX := @za x
    have := (disjoint_left.mp zl) (a:=x)
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  · rw [card_union_of_disjoint zl];omega
  · rw [card_sdiff_of_subset la];omega

theorem crossing (h : Cover H V ω 0) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (rk : k=4*d+m) (bud : T=3*d+m)
    (pd : 0 < d) (zm : z ≤ m) :
    ∃ A ∈ H, ∃ Z ⊆ A, Z.card = z ∧
    ∀ a b : ℕ, a+b+z=m → ∀ I J : Finset α,
      I ∪ J = A → I ∩ J = Z → I.card = 2*d+b+z → J.card = 2*d+a+z →
      Resiste (contacts H A I) (a+1) ∧ Resiste (contacts H A J) (b+1) ∧
        ∀ P ∈ contacts H A I, ∀ Q ∈ contacts H A J,
          z ≤ (positive ω (P ∩ Q)).card := by
  obtain ⟨A,ha,Z,za,cz,best⟩ := chooseRow h hr un (by omega : z ≤ k)
  refine ⟨A,ha,Z,za,cz,?_⟩
  intro a b sum I J part meet ci cj
  have ia : I ⊆ A := part ▸ (subset_union_left : I ⊆ I ∪ J)
  have ja : J ⊆ A := part ▸ (subset_union_right : J ⊆ I ∪ J)
  have zi : Z ⊆ I := meet ▸ (inter_subset_left : I ∩ J ⊆ I)
  have zj : Z ⊆ J := meet ▸ (inter_subset_right : I ∩ J ⊆ J)
  refine ⟨contactsResist hr un (by omega) (by omega) ha ia,
    contactsResist hr un (by omega) (by omega) ha ja,?_⟩
  intro P hp Q hq
  rw [← cz]
  exact commonExact h hr un (by omega) ha part.ge za zi zj (by omega) best hp hq

/-- A combinatorial obstruction. For each possible anchor and z-subset
there is one contrary pair of contacts. No weights occur in the test. -/
def bad (H : Set (Finset α)) (z w : ℕ) : Prop :=
  ∀ A ∈ H, ∀ Z : Finset α, Z ⊆ A → Z.card = z →
    ∃ I J : Finset α, A ⊆ I ∪ J ∧ Z ⊆ I ∧ Z ⊆ J ∧
      ∃ P ∈ contacts H A I, ∃ Q ∈ contacts H A J, (P ∩ Q).card ≤ w

theorem obstruction (h : Cover H V ω δ) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (tk : T ≤ k) (zt : z < T) (wz : w ≤ z)
    (fail : bad H z w) :
    ((z : ℚ)-w)*((T : ℚ)-z) ≤ k*(3*(k : ℚ)-2*z-w)*δ := by
  obtain ⟨A,ha,Z,za,cz,best⟩ := chooseRow h hr un (by omega : z ≤ k)
  obtain ⟨I,J,part,zi,zj,P,hp,Q,hq,small⟩ := fail A ha Z za cz
  have sz := (card_le_card (filter_subset (fun x => 0 < ω x) (P ∩ Q))).trans small
  change (positive ω (P ∩ Q)).card ≤ w at sz
  have nn : 0 ≤ δ := by
    by_contra! neg
    have := commonStrict h neg hr un tk ha part za zi zj (by omega) best hp hq
    omega
  have pay := commonCost h hr un tk ha part za zi zj (by omega) best hp hq (by omega)
  rw [cz] at pay
  have nk : 0 ≤ (k : ℚ)-z := sub_nonneg.mpr (Nat.cast_le.mpr (zt.le.trans tk))
  by_cases pos : 0 ≤ (T : ℚ)-z-k*δ
  · have size : ((positive ω (P ∩ Q)).card : ℚ) ≤ w := Nat.cast_le.mpr sz
    linarith only [pay,mul_le_mul_of_nonneg_right size pos]
  have gap : 0 ≤ (z : ℚ)-w := sub_nonneg.mpr (Nat.cast_le.mpr wz)
  linarith only [mul_nonpos_of_nonneg_of_nonpos gap (le_of_not_ge pos),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℚ) k) nk) nn]

theorem emptyObstruction (h : Cover H V ω δ) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (zk : z ≤ k) (fail : bad H z 0) :
    (z : ℚ) ≤ 3*k*δ := by
  obtain ⟨A,ha,Z,za,cz,best⟩ := chooseRow h hr un zk
  obtain ⟨I,J,part,zi,zj,P,hp,Q,hq,small⟩ := fail A ha Z za cz
  have pay := commonWeight h ha part za zi zj hp hq
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero small)] at pay
  simp only [positive,filter_empty,sum_empty,zero_add] at pay
  obtain ⟨W,wa,cw,hav⟩ := average (B:=A) (n:=z) (by rw [un _ ha];exact zk) ω
  rw [un _ ha] at hav
  have lo := mul_le_mul_of_nonneg_left (h.covers A ha) (Nat.cast_nonneg (α:=ℚ) z)
  have hi := (best A ha W wa (cw.trans cz.symm)).trans pay
  linarith only [lo,hav,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℚ) k)]

#print axioms crossing
#print axioms obstruction
#print axioms emptyObstruction
end ContactWeights
