import BarrierOne

/-!
Sharp load threshold for the classification A,A,A,B,B,B.
This sharpness statement concerns classification only.
-/
namespace PairBarrier.Data
open Seis Cobertura Amplitud Finset
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {R : Lista α}

theorem small_is_zero (rows : ∀ i, R i ∈ M.family) (few : load R < 4*m) :
    load R=0 := by
  have refs := M.bases_sharp rows few
  apply low_of_three
  intro x
  by_contra! hx
  obtain ⟨i,p⟩ := card_pos.mp (show 0<(occ R x).card by omega)
  have xi := mem_occ.mp p
  have paid (y : α) (yi : y ∈ R i) : 1 ≤ (occ R y).card-3 := by
    have sub : occ R x ⊆ occ R y := by
      intro j h
      rw [mem_occ] at h ⊢
      have dis : x ∈ M.A → x ∈ M.B → False := fun a b => disjoint_left.mp M.sep a b
      have := refs i
      have := refs j
      grind
    have := card_le_card sub
    omega
  have lo := sum_le_sum (s:=R i) paid
  rw [sum_const,Nat.nsmul_eq_mul,M.uniform (rows i)] at lo
  have hi := mass_bound R (R i)
  unfold mass at hi
  omega

theorem classify_sharp (rows : ∀ i, R i ∈ M.family) (few : load R < 4*m) :
    (∀ i, R i = M.A ∨ R i = M.B) ∧ (copies R M.A).card = 3 ∧ (copies R M.B).card = 3 :=
  M.classify rows (by rw [M.small_is_zero rows few]; omega)

theorem boundary : ∃ R : Lista α, (∀ i, R i ∈ M.family) ∧ load R=4*m ∧
    ∃ i, R i ≠ M.A ∧ R i ≠ M.B := by
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (s:=M.X) (n:=m) (by rw [M.cx]; omega)
  let F := M.Y ∪ S
  have baseF : M.Base F := by
    refine ⟨union_subset subset_union_right (sub.trans subset_union_left),?_⟩
    rw [show F = _ from rfl,card_union_of_disjoint (M.xy.symm.mono_right sub),M.cy,sz]
    omega
  have memF : F ∈ M.family := Or.inr (Or.inr baseF)
  let R := lista M.A M.A M.A M.B M.B F
  have deg (x : α) :
      (x ∈ S → (occ R x).card=4) ∧ (x ∉ S → (occ R x).card≤3) := by
    have xa : x ∈ S → x ∈ M.A := fun p => mem_union_left _ (sub p)
    have yb : x ∈ M.Y → x ∈ M.B := fun p => mem_union_left _ p
    have dis : x ∈ M.A → x ∈ M.B → False := fun a b => disjoint_left.mp M.sep a b
    have uf : x ∈ F ↔ x ∈ M.Y ∨ x ∈ S := mem_union
    unfold R
    rw [seisFilas]
    unfold grado ind
    split_ifs <;> grind
  have ss : S ⊆ base R := fun x h => en_base (by rw [(deg x).1 h]; omega)
  have per (x : α) (_ : x ∈ base R) : wt R x = if x ∈ S then 4 else 0 := by
    unfold wt
    by_cases h : x ∈ S
    · simp [h,(deg x).1 h]
    · have := (deg x).2 h
      simp [h,show (occ R x).card-3=0 by omega]
  refine ⟨R,?_,?_,5,?_,?_⟩
  · intro i
    fin_cases i <;> first | exact M.memA | exact M.memB | exact memF
  · have filter : (base R).filter (fun x => x ∈ S) = S := by
      ext x
      simp only [mem_filter]
      exact ⟨And.right,fun p => ⟨ss p,p⟩⟩
    unfold load
    rw [sum_congr rfl per,← sum_filter,filter,sum_const,Nat.nsmul_eq_mul,sz]
    omega
  · change F ≠ M.A
    intro e
    obtain ⟨x,h⟩ := M.meet baseF M.memB
    rw [e] at h
    exact disjoint_left.mp M.sep (mem_inter.mp h).1 (mem_inter.mp h).2
  · change F ≠ M.B
    intro e
    obtain ⟨x,h⟩ := M.meet baseF M.memA
    rw [e] at h
    exact disjoint_left.mp M.sep (mem_inter.mp h).2 (mem_inter.mp h).1

#print axioms small_is_zero
#print axioms classify_sharp
#print axioms boundary
end PairBarrier.Data
