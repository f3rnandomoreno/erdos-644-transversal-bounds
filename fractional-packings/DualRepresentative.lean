import DualOptimal

/-!
A finite family preserving every query up to a given budget. This is
the elementary bounded-search-tree version of representative families.
-/
open Finset
namespace FractionalDual.Representative
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)} {s k : ℕ}

def keeps (H : Set (Finset α)) (R : Finset (Finset α)) (s : ℕ) :=
  (∀ A ∈ R, A ∈ H) ∧ ∀ X : Finset α, X.card ≤ s →
    (∃ A ∈ H, Disjoint A X) → ∃ A ∈ R, Disjoint A X

theorem finite (rank : ∀ A ∈ H, A.card ≤ k) (s : ℕ) :
    ∃ R : Finset (Finset α), keeps H R s ∧ R.card ≤ (k+1)^s := by
  classical
  induction s generalizing H with
  | zero =>
    by_cases some : ∃ A, A ∈ H
    · obtain ⟨A,h⟩ := some
      refine ⟨{A},⟨by simpa using h,?_⟩,by simp⟩
      intro X hx _
      have eq : X = ∅ := card_eq_zero.mp (by omega)
      exact ⟨A,by simp,by simp [eq]⟩
    refine ⟨∅,⟨by simp,?_⟩,by simp⟩
    rintro X _ ⟨A,h,_⟩
    exact (some ⟨A,h⟩).elim
  | succ s ih =>
    by_cases some : ∃ A, A ∈ H
    · obtain ⟨A,h⟩ := some
      let missed := fun x : α => {B | B ∈ H ∧ x ∉ B}
      have all (x : α) : ∃ F, keeps (missed x) F s ∧ F.card ≤ (k+1)^s :=
        ih (H:=missed x) (fun B hb => rank B hb.1)
      choose F q using all
      let R := insert A (A.biUnion F)
      refine ⟨R,⟨?_,?_⟩,?_⟩
      · intro B hb
        rcases mem_insert.mp hb with rfl|u
        · exact h
        obtain ⟨x,_,f⟩ := mem_biUnion.mp u
        exact ((q x).1.1 B f).1
      · rintro X hx ⟨B,hb,miss⟩
        by_cases no : Disjoint A X
        · exact ⟨A,mem_insert_self _ _,no⟩
        obtain ⟨x,xa,xx⟩ := not_disjoint_iff.mp no
        have m : (X.erase x).card ≤ s := by rw [card_erase_of_mem xx]; omega
        have b : B ∈ missed x := ⟨hb,fun xb => disjoint_left.mp miss xb xx⟩
        obtain ⟨C,c,d⟩ := (q x).1.2 _ m ⟨B,b,miss.mono_right (erase_subset _ _)⟩
        refine ⟨C,mem_insert_of_mem (mem_biUnion.mpr ⟨x,xa,c⟩),?_⟩
        apply disjoint_left.mpr
        intro y yc yx
        have ne : y ≠ x := fun e => ((q x).1.1 C c).2 (e ▸ yc)
        exact disjoint_left.mp d yc (mem_erase.mpr ⟨ne,yx⟩)
      · have top : (A.biUnion F).card ≤ k*(k+1)^s := calc
          _ ≤ ∑ x ∈ A, (F x).card := card_biUnion_le
          _ ≤ ∑ _x ∈ A, (k+1)^s := sum_le_sum (fun x _ => (q x).2)
          _ = A.card*(k+1)^s := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
          _ ≤ _ := Nat.mul_le_mul_right _ (rank A h)
        have one : 0 < (k+1)^s := Nat.pow_pos (Nat.succ_pos k)
        unfold R
        rw [pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((k+1)^s)]
        exact (card_insert_le _ _).trans (Nat.add_le_add top one)
    refine ⟨∅,⟨by simp,?_⟩,by simp⟩
    rintro X _ ⟨A,h,_⟩
    exact (some ⟨A,h⟩).elim

#print axioms finite
end FractionalDual.Representative
