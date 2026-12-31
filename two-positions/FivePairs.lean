import FiveIncidence
import TwoMasks

/-!
Two-element masks as edges. A pair mask on one side covers the
entire opposite part with its two indices.
-/
namespace FiveMasks
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ}

theorem contains_pair {P : Finset ι} {i j : ι} (h : P.card=2)
    (ne : i≠j) (a : i∈P) (b : j∈P) : P={i,j} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b))
  simp [ne,h]

theorem pair_at {P : Finset ι} {i : ι} (h : P.card=2) (a : i∈P) :
    ∃ j, i≠j ∧ P={i,j} := by
  obtain ⟨j,k,ne,e⟩ := card_eq_two.mp h
  simp only [e,mem_insert,mem_singleton] at a
  rcases a with rfl|rfl
  · exact ⟨k,ne,e⟩
  exact ⟨j,ne.symm,e.trans (pair_comm _ _)⟩

theorem hits_pair {P Q : Finset ι} {i j : ι} (e : Q={i,j}) (h : (P ∩ Q).Nonempty) :
    i∈P ∨ j∈P := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨a,b⟩ := mem_inter.mp hu
  simp only [e,mem_insert,mem_singleton] at b
  rcases b with rfl|rfl
  · exact Or.inl a
  · exact Or.inr a

theorem triangle_two {P : Finset ι} {i j k : ι} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (a : i∈P ∨ j∈P) (b : i∈P ∨ k∈P) (c : j∈P ∨ k∈P) :
    2 ≤ (({i,j,k} : Finset ι) ∩ P).card := by
  by_contra! h
  have one := card_le_one.mp (show (({i,j,k} : Finset ι) ∩ P).card ≤ 1 by omega)
  have f : i∈P → j∈P → False :=
    fun p q => ij (one _ (mem_inter.mpr ⟨by simp,p⟩) _ (mem_inter.mpr ⟨by simp,q⟩))
  have g : i∈P → k∈P → False :=
    fun p q => ik (one _ (mem_inter.mpr ⟨by simp,p⟩) _ (mem_inter.mpr ⟨by simp,q⟩))
  have l : j∈P → k∈P → False :=
    fun p q => jk (one _ (mem_inter.mpr ⟨by simp,p⟩) _ (mem_inter.mpr ⟨by simp,q⟩))
  tauto

namespace Scheme
variable (s : Scheme α ι m)
variable {x y : α} {i j : ι}

theorem nz (large : 8*m<s.V.card) : s.Z.Nonempty ∧ s.W.Nonempty := by
  obtain ⟨z,w,_⟩ := s.statistics large
  exact ⟨card_pos.mp (by omega),card_pos.mp (by omega)⟩

theorem z_data (z : x∈s.Z) : x∈s.X ∧ (s.p x).card=2 := mem_filter.mp z
theorem w_data (w : y∈s.W) : y∈s.V ∧ (s.q y).card=2 := mem_filter.mp w

theorem zu : Disjoint s.Z s.U := by
  refine disjoint_left.mpr ?_
  intro x z u
  have := (s.z_data z).2
  have := s.degree_u u
  omega

theorem zw (z : x∈s.Z) (w : y∈s.W) : (s.p x ∩ s.q y).Nonempty :=
  s.xy _ (s.z_data z).1 _ (s.vy (s.w_data w).1) (Or.inr (s.w_data w).1)

theorem z_mask (z : x∈s.Z) : s.V.card ≤ mass s.Y s.q (s.p x) :=
  (s.cross_xy (s.z_data z).1).2

theorem w_mask (w : y∈s.W) : s.X.card ≤ mass s.X s.p (s.q y) :=
  meets_lower (Subset.refl _) fun x h => by
    rw [inter_comm]
    exact s.xy _ h _ (s.vy (s.w_data w).1) (Or.inr (s.w_data w).1)

theorem p_mem (z : x∈s.Z) (p : i∈s.p x) : i∈s.I := s.pi x (s.z_data z).1 p

theorem q_mem (w : y∈s.W) (p : i∈s.q y) : i∈s.I := s.qi y (s.vy (s.w_data w).1) p

theorem w_cost (w : y∈s.W) (ne : i≠j) (p : s.q y={i,j}) :
    s.b i+s.b j≤7*m := by
  have low := s.w_mask w
  have sum := s.total (s.qi _ (s.vy (s.w_data w).1))
  have size := (s.w_data w).2
  have nx := s.nx
  have eq : mass s.Y s.q (s.q y) = s.b i+s.b j := by
    rw [p,mass,sum_pair ne]
    rfl
  rw [size] at sum
  omega

theorem z_cost (z : x∈s.Z) (ne : i≠j) (p : s.p x={i,j}) :
    s.a i+s.a j+s.V.card≤16*m := by
  have low := s.z_mask z
  have sum := s.total (s.pi _ (s.z_data z).1)
  have size := (s.z_data z).2
  have eq : mass s.X s.p (s.p x) = s.a i+s.a j := by
    rw [p,mass,sum_pair ne]
    rfl
  rw [size] at sum
  omega

theorem z_lifts (z : x∈s.Z) (p : s.p x={i,j}) : s.U ⊆ s.A i ∪ s.A j := by
  intro u h
  have hit := s.xx x (s.z_data z).1 u h
  rw [inter_comm] at hit
  rcases hits_pair p hit with a|b
  · exact mem_union_left _ (mem_filter.mpr ⟨s.ux h,a⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨s.ux h,b⟩)

theorem w_lifts (w : y∈s.W) (q : s.q y={i,j}) : s.X ⊆ s.A i ∪ s.A j := by
  intro x h
  have hit := s.xy x h y (s.vy (s.w_data w).1) (Or.inr (s.w_data w).1)
  rcases hits_pair q hit with a|b
  · exact mem_union_left _ (mem_filter.mpr ⟨h,a⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨h,b⟩)

#print axioms w_cost
#print axioms z_cost
#print axioms z_lifts
#print axioms w_lifts
end Scheme
end FiveMasks
