import TrimModel

/-!
Extra margin for retaining two positions. Even where the three-and-three
description first breaks down, both-position tests are still passed.
The rectangle method is due to Plasma AI.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura Amplitud
variable {α : Type*} [DecidableEq α] {m T₀ : ℕ} (M : Data α m)
variable {R : Lista α} {i j : Idx} {F Z : Finset α}

def rect (F : Finset α) := (M.X \ F) ×ˢ (M.Y \ F)

private theorem sums (f : M.Base F) :
    (M.X \ F).card + (M.Y \ F).card = 8*m := by
  have dis : Disjoint (M.X \ F) (M.Y \ F) :=
    (M.xy.mono_left sdiff_subset).mono_right sdiff_subset
  have h := M.omitted f
  rwa [U,union_sdiff_distrib,card_union_of_disjoint dis] at h

theorem area_cap (f : F ∈ M.family) :
    (M.rect F).card ≤ 16*m*m := by
  rw [rect,card_product]
  rcases f with rfl|rfl|p
  · rw [sdiff_eq_empty_iff_subset.mpr (show M.X ⊆ M.A from subset_union_left)]
    simp
  · rw [sdiff_eq_empty_iff_subset.mpr (show M.Y ⊆ M.B from subset_union_left)]
    simp
  have h := M.sums p
  generalize (M.X \ F).card = a at h ⊢
  generalize (M.Y \ F).card = b at h ⊢
  have eq : (a+b)*(a+b) = (8*m)*(8*m) := by rw [h]
  nlinarith [sq_nonneg ((a:ℤ)-b)]

theorem two_base (rows : ∀ i, R i ∈ M.family) (ne : i ≠ j)
    (fi : M.Base (R i)) (fj : M.Base (R j)) : 8*m ≤ load R := by
  have ji : j ∈ (univ : Finset Idx).erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have p := degree_bound R M.U
  rw [M.cu,← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ ji,
    inter_eq_right.mpr fi.1,fi.2,inter_eq_right.mpr fj.1,fj.2] at p
  have l := sum_le_sum (s:=(univ.erase i).erase j) (f:=fun _ => 9*m)
    (g:=fun j => (M.U ∩ R j).card) (fun j _ => M.big (rows j))
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem ji,card_erase_of_mem (mem_univ i),seis] at l
  omega

private theorem mixed_mass (R : Lista α) {V : Finset α} (i : Idx)
    (neq : R i ≠ F) (triple : 3 ≤ (copies R F).card) (sub : V ⊆ F) :
    4*(V ∩ R i).card ≤ load R := by
  have p (x : α) (h : x ∈ V ∩ R i) : 1 ≤ (occ R x).card-3 := by
    obtain ⟨v,r⟩ := mem_inter.mp h
    have low : insert i (copies R F) ⊆ occ R x := by
      intro j z
      rw [mem_occ]
      rcases mem_insert.mp z with rfl|q
      · exact r
      · rw [(mem_filter.mp q).2]
        exact sub v
    have n : i ∉ copies R F := fun o => neq (mem_filter.mp o).2
    have t := card_le_card low
    rw [card_insert_of_notMem n] at t
    omega
  have lo := sum_le_sum (s:=V ∩ R i) p
  rw [sum_const,Nat.nsmul_eq_mul] at lo
  have hi := mass_bound R (V ∩ R i)
  unfold mass at hi
  omega

theorem narrow_side (rows : ∀ i, R i ∈ M.family) (few : load R < 8*m)
    (basei : M.Base (R i)) :
    4*(M.X ∩ R i).card ≤ load R ∨ 4*(M.Y ∩ R i).card ≤ load R := by
  have sub : (univ.erase i) ⊆ copies R M.A ∪ copies R M.B := by
    intro j h
    have ne := (mem_erase.mp h).1.symm
    simp only [mem_union,copies,mem_filter,mem_univ,true_and]
    rcases rows j with a|b|c
    · exact Or.inl a
    · exact Or.inr b
    exact (not_lt_of_ge (M.two_base rows ne basei c) few).elim
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [card_erase_of_mem (mem_univ i),seis] at count
  by_cases a : 3 ≤ (copies R M.A).card
  · left
    have ne : R i ≠ M.A := by
      intro eq
      obtain ⟨x,h⟩ := M.meet basei M.memB
      rw [eq] at h
      exact disjoint_left.mp M.sep (mem_inter.mp h).1 (mem_inter.mp h).2
    exact mixed_mass R i ne a subset_union_left
  right
  have ne : R i ≠ M.B := by
    intro eq
    obtain ⟨x,h⟩ := M.meet basei M.memA
    rw [eq] at h
    exact disjoint_left.mp M.sep (mem_inter.mp h).2 (mem_inter.mp h).1
  exact mixed_mass R i ne (by omega) subset_union_left

private theorem numeric {p a b : ℕ} (few : p<8*m)
    (threshold : 40*m*p < p*p+160*m*m)
    (sum : a+b=8*m) (low : 4*(m+a) ≤ p) : a*b < m*m := by
  have cross := Nat.mul_le_mul (show 4*(m+a) ≤ p by omega)
    (show p+4*a ≤ 36*m by omega)
  nlinarith [congrArg (fun z => z*a) sum]

theorem light_area (rows : ∀ i, R i ∈ M.family) (few : load R < 8*m)
    (threshold : 40*m*load R < load R*load R+160*m*m)
    (basei : M.Base (R i)) : (M.rect (R i)).card < m*m := by
  have x := card_sdiff_add_card_inter M.X (R i)
  have y := card_sdiff_add_card_inter M.Y (R i)
  rw [M.cx] at x
  rw [M.cy] at y
  have s := M.sums basei
  rw [rect,card_product]
  rcases M.narrow_side rows few basei with l|l
  · rw [mul_comm]
    exact numeric few threshold (by omega) (by omega)
  exact numeric few threshold s (by omega)

theorem trim_boundary (good : M.Good Z T₀) :
    ∃ R : Lista α, (∀ i, R i ∈ M.trim Z) ∧ load R=4*m ∧
      ∃ i, R i ≠ M.A ∧ R i ≠ M.B := by
  obtain ⟨R,rows,eq,exc⟩ := M.boundary
  refine ⟨R,?_,eq,exc⟩
  intro i
  have p := rows i
  rcases p with a|b|base
  · rw [a]
    exact good.left
  · rw [b]
    exact good.right
  refine ⟨rows i,?_⟩
  have lo := M.narrow_side rows (by have := M.pos; omega) base
  have x := card_sdiff_add_card_inter M.X (R i)
  have y := card_sdiff_add_card_inter M.Y (R i)
  rw [M.cx] at x
  rw [M.cy] at y
  have s := M.sums base
  rcases lo with l|l
  · have all : M.Y ⊆ R i := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    obtain ⟨z,p⟩ := good.right.2
    obtain ⟨zb,zz⟩ := mem_inter.mp p
    have zy : z ∈ M.U ∩ M.B := mem_inter.mpr ⟨good.core zz,zb⟩
    rw [M.bu] at zy
    exact ⟨z,mem_inter.mpr ⟨all zy,zz⟩⟩
  have all : M.X ⊆ R i := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  obtain ⟨z,p⟩ := good.left.2
  obtain ⟨za,zz⟩ := mem_inter.mp p
  have zx : z ∈ M.U ∩ M.A := mem_inter.mpr ⟨good.core zz,za⟩
  rw [M.au] at zx
  exact ⟨z,mem_inter.mpr ⟨all zx,zz⟩⟩

#print axioms two_base
#print axioms narrow_side
#print axioms light_area
#print axioms trim_boundary
end PairBarrier.Data
