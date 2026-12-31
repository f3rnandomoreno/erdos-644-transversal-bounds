import BarrierModel

/-!
For a ground set of size at most twice the rank, the prescribed
two-row payment needs no seven-row assumption. Every veto of the given
size works, and the entire reply family serves as the large class.
-/
namespace PairBarrier
open Cobertura Finset
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {W A B D F G Z : Finset α} {k T r : ℕ}

def replies (H : Set (Finset α)) (Z : Finset α) :=
  {F ∈ H | Disjoint F Z}

theorem residual (hr : Resiste H (T+1)) (size : Z.card+r ≤ T) :
    Resiste (replies H Z) (r+1) := by
  intro V small
  have := card_union_le Z V
  obtain ⟨F,f,dis⟩ := hr (Z ∪ V) (by omega)
  obtain ⟨dz,dv⟩ := disjoint_union_right.mp dis
  exact ⟨F,⟨f,dz⟩,dv⟩

theorem charges (small : W.card ≤ 2*k)
    (un : ∀ F ∈ H, F.card=k) (within : ∀ F ∈ H, F ⊆ W)
    (a : A∈H) (b : B∈H) (zw : Z ⊆ W) (f : F ∈ replies H Z) (g : G ∈ replies H Z) :
    Z.card ≤ (F ∩ G).card ∧
    (F ∩ G).card ≤ (F ∩ G ∩ (A ∪ B)).card + (A ∩ B).card := by
  have fg := union_subset (within F f.1) (within G g.1)
  have fz := card_le_card (union_subset fg zw)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨f.2,g.2⟩)] at fz
  have ub := card_le_card (union_subset
    ((show F ∩ G ⊆ F from inter_subset_left).trans (within F f.1))
    (union_subset (within A a) (within B b)))
  have := card_union_add_card_inter F G
  have := card_union_add_card_inter A B
  have := card_union_add_card_inter (F ∩ G) (A ∪ B)
  have := un F f.1
  have := un G g.1
  have := un A a
  have := un B b
  omega

/-- In a small universe, every veto Z on every row D works. This
includes the two lower bounds from Theorem 4 of Live Contacts. -/
theorem prescribed_radius (small : W.card ≤ 2*k) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (within : ∀ F ∈ H, F ⊆ W)
    (low : 3*k ≤ 4*T) (high : T ≤ k) (radius : 9*r < 4*T)
    (a : A∈H) (b : B∈H) (far : (A ∩ B).card+T ≤ k) (d : D∈H) :
    (∃ Z ⊆ D, Z.card=T-r) ∧
    ∀ Z ⊆ D, Z.card=T-r →
    Resiste (replies H Z) (r+1) ∧
    ∀ F ∈ replies H Z, ∀ G ∈ replies H Z,
      5*T < 9*(F ∩ G).card ∧ 2*T < k+3*(F ∩ G ∩ (A ∪ B)).card ∧
      k < 6*(F ∩ G ∩ (A ∪ B)).card := by
  constructor
  · exact exists_subset_card_eq (by rw [un D d]; omega)
  intro Z zd size
  refine ⟨residual hr (by omega),?_⟩
  intro F f G g
  obtain ⟨l,u⟩ := charges small un within a b (zd.trans (within D d)) f g
  omega

theorem prescribed (small : W.card ≤ 2*k) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (within : ∀ F ∈ H, F ⊆ W)
    (rank : 0<k) (low : 3*k ≤ 4*T) (high : T ≤ k) (radius : 9*r+5*k ≤ 7*T)
    (a : A∈H) (b : B∈H) (far : (A ∩ B).card+T ≤ k) (d : D∈H) :
    (∃ Z ⊆ D, Z.card=T-r) ∧
    ∀ Z ⊆ D, Z.card=T-r →
    Resiste (replies H Z) (r+1) ∧
    ∀ F ∈ replies H Z, ∀ G ∈ replies H Z,
      5*T < 9*(F ∩ G).card ∧ 2*T < k+3*(F ∩ G ∩ (A ∪ B)).card ∧
      k < 6*(F ∩ G ∩ (A ∪ B)).card :=
  prescribed_radius small hr un within low high (by omega) a b far d

/-- At the 4/5 example, the second branch of the three-row inequality
also holds just by the ground-set bound. -/
theorem triangle (small : W.card ≤ 2*k) (budget : 10*T < 9*k)
    (aa : A ⊆ W) (bb : B ⊆ W) (dd : D ⊆ W)
    (a : A.card=k) (b : B.card=k) (d : D.card=k) :
    let i := (A ∩ B).card
    let j := (A ∩ D).card
    let l := (B ∩ D).card
    let h := (A ∩ B ∩ D).card
    5*T + 3*min i (min j l) + 6*h < 6*(i+j+l) := by
  dsimp only
  have ub := card_le_card (union_subset (union_subset aa bb) dd)
  have := card_union_add_card_inter A B
  have u := card_union_add_card_inter (A ∪ B) D
  rw [union_inter_distrib_right] at u
  have s := card_union_add_card_inter (A ∩ D) (B ∩ D)
  have eq : A ∩ D ∩ (B ∩ D) = A ∩ B ∩ D := by
    ext x
    simp only [mem_inter]
    tauto
  rw [eq] at s
  have := card_le_card (show A ∩ B ∩ D ⊆ A ∩ B from inter_subset_left)
  have := card_le_card (show A ∩ B ∩ D ⊆ A ∩ D from inter_subset_inter inter_subset_left (Subset.refl _))
  have := card_le_card (show A ∩ B ∩ D ⊆ B ∩ D from inter_subset_inter inter_subset_right (Subset.refl _))
  omega

#print axioms residual
#print axioms charges
#print axioms prescribed_radius
#print axioms prescribed
#print axioms triangle
end PairBarrier
