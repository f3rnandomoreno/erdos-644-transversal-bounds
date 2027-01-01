import ContactDouble
import ContactMaximum

/-!
Contacts across two overlapping requests on one anchor. The same
maximum-weight subset works for all decompositions of the remaining
coordinates, before either pair is chosen.
-/
open Finset Cobertura Seis Amplitud TripleCharge CoverWeights Positive
namespace ContactWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F V Z U P Q I J : Finset α} {k T z : ℕ}
variable {ω : α → ℚ} {μ δ : ℚ}

private theorem toDouble (ha : A ∈ H) (ab : admissiblePair H A I B C) :
    doubles A B C ∈ doublesOf H A ∧ Disjoint (doubles A B C) I ∧
    doubles A B C \ A = B ∩ C := by
  obtain ⟨hb,hc,bi,ci,bc⟩ := ab
  have n : Disjoint (A ∩ B) C := by
    refine disjoint_left.mpr fun x h xc => ?_
    obtain ⟨xa,xb⟩ := mem_inter.mp h
    exact disjoint_left.mp bc (mem_inter.mpr ⟨xb,xc⟩) xa
  refine ⟨⟨ha,B,hb,C,hc,n,rfl⟩,disjoint_union_left.mpr
    ⟨bi.mono_left inter_subset_right,ci.mono_left inter_subset_right⟩,?_⟩
  ext x
  have := (disjoint_left.mp bc) (a:=x)
  simp only [mem_sdiff,mem_union,mem_inter,doubles] at this ⊢
  tauto

theorem commonWeight (h : Cover H V ω δ) (ha : A ∈ H)
    (part : A ⊆ I ∪ J) (za : Z ⊆ A) (zi : Z ⊆ I) (zj : Z ⊆ J)
    (hp : P ∈ contacts H A I) (hq : Q ∈ contacts H A J) :
    (∑ x ∈ Z, ω x) ≤ (∑ x ∈ positive ω (P ∩ Q), ω x) + 3*δ := by
  obtain ⟨B,C,ab,rfl⟩ := hp
  obtain ⟨D,E,ad,rfl⟩ := hq
  obtain ⟨p,pi,eq⟩ := toDouble ha ab
  obtain ⟨q,qj,eq'⟩ := toDouble ha ad
  have changeSet : doubles A B C ∩ doubles A D E = (B ∩ C) ∩ (D ∩ E) := by
    rw [← eq,← eq']
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun ⟨a,b⟩ => by
      have out : x ∉ A := fun m => (mem_union.mp (part m)).elim
        (disjoint_left.mp pi a) (disjoint_left.mp qj b)
      exact ⟨⟨a,out⟩,b,out⟩,
      fun ⟨⟨a,_⟩,b,_⟩ => ⟨a,b⟩⟩
  have bound := doubleCost h p q (za.trans (h.inside A ha)) (pi.mono_right zi) (qj.mono_right zj)
  rw [changeSet] at bound
  exact bound

theorem commonCost (h : Cover H V ω δ) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (tk : T ≤ k) (ha : A ∈ H)
    (part : A ⊆ I ∪ J) (za : Z ⊆ A) (zi : Z ⊆ I) (zj : Z ⊆ J)
    (zt : Z.card ≤ T) (best : maximum H ω Z)
    (hp : P ∈ contacts H A I) (hq : Q ∈ contacts H A J)
    (small : (positive ω (P ∩ Q)).card ≤ Z.card) :
    ((Z.card : ℚ)-(positive ω (P ∩ Q)).card) * ((T : ℚ)-Z.card-k*δ) ≤
      3*(k : ℚ)*((k : ℚ)-Z.card)*δ := by
  have price := commonWeight h ha part za zi zj hp hq
  obtain ⟨B,C,ab,rfl⟩ := hp
  have sub : positive ω ((B ∩ C) ∩ Q) ⊆ B :=
    (filter_subset _ _).trans (inter_subset_left.trans inter_subset_left)
  exact count h hr un tk (za.trans (h.inside A ha)) zt best ab.1 sub price small

theorem commonExact (h : Cover H V ω 0) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (tk : T ≤ k) (ha : A ∈ H)
    (part : A ⊆ I ∪ J) (za : Z ⊆ A) (zi : Z ⊆ I) (zj : Z ⊆ J)
    (zt : Z.card < T) (best : maximum H ω Z)
    (hp : P ∈ contacts H A I) (hq : Q ∈ contacts H A J) :
    Z.card ≤ (positive ω (P ∩ Q)).card := by
  by_contra! no
  have cost := commonCost h hr un tk ha part za zi zj zt.le best hp hq no.le
  have p := mul_pos
    (sub_pos.mpr (Nat.cast_lt (α:=ℚ) |>.mpr no)) (sub_pos.mpr (Nat.cast_lt (α:=ℚ) |>.mpr zt))
  linarith only [cost,p]

/-- At mass strictly below two, equality in the cardinal bound is
also impossible. -/
theorem commonStrict (h : Cover H V ω δ) (neg : δ < 0) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (tk : T ≤ k) (ha : A ∈ H)
    (part : A ⊆ I ∪ J) (za : Z ⊆ A) (zi : Z ⊆ I) (zj : Z ⊆ J)
    (zt : Z.card < T) (best : maximum H ω Z)
    (hp : P ∈ contacts H A I) (hq : Q ∈ contacts H A J) :
    Z.card < (positive ω (P ∩ Q)).card := by
  by_contra! no
  have cost := commonCost h hr un tk ha part za zi zj zt.le best hp hq no
  have p := sub_nonneg.mpr (Nat.cast_le (α:=ℚ) |>.mpr no)
  have kt := zt.trans_le tk
  have kp : (0 : ℚ) < k := Nat.cast_pos.mpr (show 0 < k by omega)
  have t := sub_pos.mpr (Nat.cast_lt (α:=ℚ) |>.mpr zt)
  have kx := sub_pos.mpr (Nat.cast_lt (α:=ℚ) |>.mpr kt)
  have u := sub_pos.mpr (show (k : ℚ)*δ < (T : ℚ)-Z.card from
    (mul_neg_of_pos_of_neg kp neg).trans t)
  exact (not_lt.mpr ((mul_nonneg p u.le).trans cost))
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) kp) kx) neg)

#print axioms commonWeight
#print axioms commonCost
#print axioms commonExact
#print axioms commonStrict
end ContactWeights
