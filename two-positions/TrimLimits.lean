import CompleteBarrier

/-!
Additional tests passed at the same time. The escape estimate includes
arbitrary prescribed supersets and arbitrary vetoes inside them.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {s T T₀ k t : ℕ}
variable {A B I Y W : Finset α} {R : Lista α}

/-- A contact estimate that depends only on the support of the six
rows and the extra row. It does not need a cap on the load. -/
theorem finite_ground (uniform : ∀ i, (R i).card=k) (a : A.card=k)
    (ground : 15*(A ∪ base R).card < 37*k ∨
      (5*load R ≤ k ∧ 240*(A ∪ base R).card < 623*k)) :
    2*min (125*T) (108*k) < 240*(A ∩ base R).card+120*k+15*load R := by
  have count := degree_bound R (base R)
  have covers (i : Idx) : (base R ∩ R i).card = k := by
    have sub : R i ⊆ base R := fun _ h => mem_biUnion.mpr ⟨i,mem_univ i,h⟩
    rw [inter_eq_right.mpr sub,uniform]
  simp_rw [covers] at count
  rw [sum_const,Nat.nsmul_eq_mul,seis] at count
  have both := card_union_add_card_inter A (base R)
  omega

namespace Data
variable (M : Data α s)

/-- Both references give the entire ground set. -/
theorem trim_four (good : M.Good W T₀) (small : 3*T₀<23*s) (high : T≤T₀)
    (a : A∈M.trim W) :
    ∃ B ∈ M.trim W, ∃ C ∈ M.trim W, ∃ D ∈ M.trim W,
      A ∩ B ∩ C = ∅ ∧ (A ∪ B ∪ C ∪ D).card = 20*s ∧
        83*T+8 < 27*(A ∪ B ∪ C ∪ D).card + 15*(10*s) := by
  have pos := M.pos
  have au : A ∪ M.A ∪ M.B ∪ A = M.W := by
    rw [union_assoc A M.A M.B]
    change A ∪ M.W ∪ A = M.W
    rw [union_eq_right.mpr (M.within a.1),union_eq_left.mpr (M.within a.1)]
  refine ⟨M.A,good.left,M.B,good.right,A,a,?_,by rw [au,M.cw],by rw [au,M.cw]; omega⟩
  exact disjoint_iff_inter_eq_empty.mp (M.sep.mono_left inter_subset_right)

/-- The selected row can include the entire part of the base outside Y.
The only size condition on Y is that it contain one row. -/
theorem trim_escape (good : M.Good W T₀) (small : 3*T₀<23*s)
    (a : A∈M.trim W) (ay : A ⊆ Y) (iy : I ⊆ Y) (limit : I.card ≤ T₀) :
    ∃ G ∈ M.trim W, Disjoint G I ∧ M.Base G ∧ G \ Y = M.U \ Y ∧
      18*s ≤ Y.card + (G \ Y).card := by
  have pos := M.pos
  have low := M.big a.1
  have inc := card_le_card (inter_subset_inter (Subset.refl M.U) ay)
  have bound := card_sdiff_add_card_inter M.U Y
  rw [M.cu] at bound
  have sub := card_le_card (show M.U ∩ Y ⊆ Y from inter_subset_right)
  obtain ⟨G,base,g,all,dis⟩ := M.trim_choose good.core good.size (by omega) limit
    (show M.U \ Y ⊆ M.U \ I from sdiff_subset_sdiff (Subset.refl _) iy) (by omega)
  have eq : G \ Y = M.U \ Y := by
    refine Subset.antisymm (sdiff_subset_sdiff base.1 (Subset.refl _)) ?_
    exact fun _ h => mem_sdiff.mpr ⟨all h,(mem_sdiff.mp h).2⟩
  exact ⟨G,g,dis,base,eq,by rw [eq]; omega⟩

/-- This includes the escape condition of PrescribedStar.anchor,
even with a smaller exterior coefficient and no additive allowance. -/
theorem trim_star (good : M.Good W T₀) (small : 3*T₀<23*s) (high : T≤T₀)
    (a : A∈M.trim W) (ay : A ⊆ Y) (size : Y.card≤10*s+T+t)
    (iy : I ⊆ Y) (limit : I.card ≤ T₀) :
    ∃ G ∈ M.trim W, Disjoint G I ∧ 8*s ≤ T+t+(G \ Y).card ∧
      4*T+2 ≤ 3*(10*s)+2*t+2*(G \ Y).card := by
  obtain ⟨G,g,dis,_,_,cost⟩ := M.trim_escape good small a ay iy limit
  exact ⟨G,g,dis,by omega,by omega⟩

theorem trim_prescribed_pair (good : M.Good W T₀) (small : 3*T₀<23*s) (high : T≤T₀)
    (rank : 10*s ≤ 2*T) (a : A∈M.trim W) (b : B∈M.trim W)
    (far : (A ∩ B).card+T≤10*s) :
    ∃ G ∈ M.trim W, Disjoint G (A ∩ B) ∧
      4*T+2 ≤ 3*(10*s)+2*(10*s-T-(A ∩ B).card)+2*(G \ (A ∪ B)).card := by
  have ka := M.uniform a.1
  have kb := M.uniform b.1
  have add := card_union_add_card_inter A B
  obtain ⟨G,g,dis,_,bill⟩ := M.trim_star (t:=10*s-T-(A ∩ B).card)
    good small high a (show A ⊆ A ∪ B from subset_union_left) (by omega)
    (show A ∩ B ⊆ A ∪ B from inter_subset_left.trans subset_union_left) (by omega)
  exact ⟨G,g,dis,bill⟩

/-- Every load passes the scalar contact test in this model. -/
theorem trim_contact (rows : ∀ i, R i ∈ M.trim W) (a : A∈M.trim W) :
    2*min (125*T) (108*(10*s)) <
      240*(A ∩ ContactReader.support R).card+120*(10*s)+15*ContactReader.load R := by
  have ground : A ∪ base R ⊆ M.W := by
    refine union_subset (M.within a.1) ?_
    intro x h
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp h
    exact M.within (rows i).1 xi
  have bound := card_le_card ground
  rw [M.cw] at bound
  have pos := M.pos
  rw [ContactReader.count]
  exact finite_ground (T:=T) (R:=R) (fun i => M.uniform (rows i).1) (M.uniform a.1)
    (.inl (by omega))

/-- The extra row is entirely covered for small-load lists. -/
theorem trim_full_support (rows : ∀ i, R i ∈ M.trim W) (few : 5*ContactReader.load R ≤ 10*s)
    (a : A∈M.trim W) :
    ContactReader.support R = M.W ∧ (A ∩ ContactReader.support R).card = 10*s := by
  rw [ContactReader.count] at few
  have old : ∀ i, R i ∈ M.family := fun i => (rows i).1
  have eq : ContactReader.support R = M.W := by
    refine Subset.antisymm ?_ ?_
    · intro x h
      obtain ⟨i,_,xi⟩ := mem_biUnion.mp h
      exact M.within (old i) xi
    intro x h
    have deg := M.degree old few x
    rw [ite_eq_left h] at deg
    exact en_base (by omega)
  exact ⟨eq,by rw [eq,inter_eq_left.mpr (M.within a.1),M.uniform a.1]⟩

#print axioms trim_four
#print axioms trim_escape
#print axioms trim_star
#print axioms trim_prescribed_pair
#print axioms trim_contact
#print axioms trim_full_support
end Data
#print axioms finite_ground
end PairBarrier
