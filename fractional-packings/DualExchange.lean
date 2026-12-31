import DualMargin

/-!
Select a list minimizing the ordered sum of contacts off its diagonal.
Only a natural-number minimum is needed, even for an infinite family.
-/
open Finset Cobertura
namespace FractionalDual.Lists
variable {ι α : Type*} [DecidableEq α] [DecidableEq ι] {H : Set (Finset α)}
variable {m N : ℕ}

def total (F : ι → Finset α) (W : Finset ι) :=
  ∑ i ∈ W, ∑ j ∈ W, if i = j then 0 else (F i ∩ F j).card

def score (F : ι → Finset α) (W : Finset ι) (A : Finset α) :=
  ∑ j ∈ W, (A ∩ F j).card

theorem split (F : ι → Finset α) {W : Finset ι} {i : ι} (hi : i ∉ W) :
    total F (insert i W) = total F W + 2 * score F W (F i) := by
  unfold total
  rw [sum_insert hi]
  have pivot : (∑ j ∈ insert i W, if i=j then 0 else (F i ∩ F j).card) =
      score F W (F i) := by
    rw [sum_insert hi, ite_eq_left rfl, zero_add]
    apply sum_congr rfl
    intro j hj
    exact ite_eq_right (by intro h; exact hi (h.symm ▸ hj))
  rw [pivot]
  have back : (∑ j ∈ W, ∑ l ∈ insert i W, if j=l then 0 else (F j ∩ F l).card) =
      score F W (F i) + total F W := by
    unfold score total
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [sum_insert hi, ite_eq_right (by intro h; exact hi (h ▸ hj)), inter_comm (F j) (F i)]
  rw [back]
  unfold total
  omega

private theorem same {F G : ι → Finset α} {W : Finset ι} (eq : ∀ i ∈ W, G i = F i) :
    total G W = total F W ∧ ∀ A, score G W A = score F W A := by
  constructor
  · apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [eq i hi, eq j hj]
  intro A
  apply sum_congr rfl
  intro i hi
  rw [eq i hi]

theorem exchange (hr : Resiste H (3*m+1)) (N : ℕ) :
    ∃ F : Fin N → Finset α, (∀ i, F i ∈ H) ∧
      ∀ i, ∀ A ∈ H, score F (univ.erase i) (F i) ≤ score F (univ.erase i) A := by
  classical
  let P := fun n : ℕ => ∃ F : Fin N → Finset α, (∀ i, F i ∈ H) ∧ total F univ = n
  obtain ⟨B,hb,_⟩ := hr ∅ (by simp)
  have ex : ∃ n, P n := ⟨_, fun _ => B, fun _ => hb, rfl⟩
  obtain ⟨F,mem,eq⟩ := Nat.find_spec ex
  refine ⟨F,mem,?_⟩
  intro i A ha
  let W := (univ : Finset (Fin N)).erase i
  let G := fun j => if i = j then A else F j
  have good : ∀ j, G j ∈ H := fun j => by unfold G; split <;> first | exact ha | exact mem j
  have le : total F univ ≤ total G univ := eq.trans_le (Nat.find_min' ex ⟨G,good,rfl⟩)
  have hi : i ∉ W := notMem_erase i _
  have ins : insert i W = univ := insert_erase (mem_univ i)
  have sameW := same (W:=W) (F:=F) (G:=G) (fun j hj => ite_eq_right (Ne.symm (mem_erase.mp hj).1))
  have gi : G i = A := ite_eq_left rfl
  rw [← ins, split F hi, split G hi, gi, sameW.1, sameW.2 A] at le
  change score F W (F i) ≤ score F W A
  omega

#print axioms split
#print axioms exchange
end FractionalDual.Lists
