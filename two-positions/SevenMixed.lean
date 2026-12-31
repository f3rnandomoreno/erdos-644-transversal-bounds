import SevenSharp

/-!
Sharp load thresholds when the initial six rows have just one base row.
In the canonical list A,A,A,B,B,F the thresholds depend on which
reference is retained.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Seis Cobertura Amplitud Finset
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {R : Lista α} {i : Idx} {F D : Finset α} {L : Finset (Finset α)}

private theorem triple_weight (R : Lista α) {V : Finset α} (i : Idx)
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

private theorem one_weight (basei : M.Base (R i))
    (other : ∀ j, j ≠ i → R j = M.A ∨ R j = M.B) :
    4*(M.X ∩ R i).card ≤ load R ∨ 4*(M.Y ∩ R i).card ≤ load R := by
  have sub : (univ.erase i) ⊆ copies R M.A ∪ copies R M.B := by
    intro j h
    simp only [mem_union,copies,mem_filter,mem_univ,true_and]
    exact other j (mem_erase.mp h).1
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [card_erase_of_mem (mem_univ i),seis] at count
  by_cases a : 3 ≤ (copies R M.A).card
  · left
    have ne : R i ≠ M.A := by
      intro eq
      obtain ⟨x,h⟩ := M.meet basei M.memB
      rw [eq] at h
      exact disjoint_left.mp M.sep (mem_inter.mp h).1 (mem_inter.mp h).2
    exact triple_weight R i ne a subset_union_left
  right
  have ne : R i ≠ M.B := by
    intro eq
    obtain ⟨x,h⟩ := M.meet basei M.memA
    rw [eq] at h
    exact disjoint_left.mp M.sep (mem_inter.mp h).2 (mem_inter.mp h).1
  exact triple_weight R i ne (by omega) subset_union_left

/-- This holds with any order or multiplicities of the two references. -/
theorem one_weight_cover (basei : M.Base (R i))
    (other : ∀ j, j ≠ i → R j = M.A ∨ R j = M.B)
    (small : load R < 12*m) (ref : D=M.A ∨ D=M.B)
    (sub : (L : Set (Finset α)) ⊆ M.family) (size : L.card ≤ 5) :
    Covered (insert D (insert (R i) L)) := by
  by_contra no
  obtain ⟨x,y⟩ := M.width_ref ref basei sub size no
  rcases M.one_weight basei other with a|b <;> omega

def mixedList (F : Finset α) := lista M.A M.A M.A M.B M.B F

theorem mixed_load (f : M.Base F) :
    Corta M.family (M.mixedList F) ∧
    load (M.mixedList F)=4*(M.X ∩ F).card := by
  let R := M.mixedList F
  let S := M.X ∩ F
  have eq : S=M.A ∩ F := by
    have q := inter_eq_right.mpr f.1
    rw [show S=M.X ∩ F from rfl,← M.au,inter_assoc,inter_left_comm M.U M.A F,q]
  have deg (x : α) :
      (x ∈ S → (occ R x).card=4) ∧ (x ∉ S → (occ R x).card≤3) := by
    have dis : x ∈ M.A → x ∈ M.B → False := fun a b => disjoint_left.mp M.sep a b
    rw [eq,mem_inter]
    unfold R mixedList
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
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j
    have fmem : F ∈ M.family := .inr (.inr f)
    fin_cases j <;> first | exact M.memA | exact M.memB | exact fmem
  · intro x
    by_cases h : x∈S
    · exact ((deg x).1 h).le
    exact ((deg x).2 h).trans (by decide)
  · have filter : (base R).filter (fun x => x ∈ S) = S := by
      ext x
      simp only [mem_filter]
      exact ⟨And.right,fun p => ⟨ss p,p⟩⟩
    change load R = 4*S.card
    unfold load
    rw [sum_congr rfl per,← sum_filter,filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]

theorem mixed_limits (f : M.Base F) (sub : (L : Set (Finset α)) ⊆ M.family)
    (size : L.card ≤ 5) :
    (load (M.mixedList F)<12*m → Covered (insert M.A (insert F L))) ∧
    (load (M.mixedList F)<16*m → Covered (insert M.B (insert F L))) := by
  have := (M.mixed_load f).2
  constructor
  · intro low
    by_contra no
    have := (M.width_range_A f sub size no).1
    omega
  intro low
  by_contra no
  have x : 4*m ≤ (M.X ∩ F).card :=
    (M.swap.width_range_A (M.swap_base.mpr f) (L:=L) (by rwa [M.swap_family]) size no).2.2.1
  omega

theorem mixed_sharp :
    (∃ F, M.Base F ∧ Corta M.family (M.mixedList F) ∧ load (M.mixedList F)=12*m ∧
      ∃ L : Finset (Finset α), L.card=5 ∧ (∀ G∈L, M.Base G) ∧
        ¬ Covered (insert M.A (insert F L))) ∧
    (∃ F, M.Base F ∧ Corta M.family (M.mixedList F) ∧ load (M.mixedList F)=16*m ∧
      ∃ L : Finset (Finset α), L.card=5 ∧ (∀ G∈L, M.Base G) ∧
        ¬ Covered (insert M.B (insert F L))) := by
  constructor
  · obtain ⟨F,f,xf,_,L,sz,b,_,no⟩ := M.width_sharp_A
    obtain ⟨c,l⟩ := M.mixed_load f
    exact ⟨F,f,c,by omega,L,sz,b,no⟩
  obtain ⟨J,cj,all,_,no,_,⟨F,f,_,xf⟩⟩ := M.width_both_B
  obtain ⟨c,l⟩ := M.mixed_load (all _ f)
  refine ⟨F,all _ f,c,by omega,J.erase F,?_,fun G g => all G (mem_erase.mp g).2,?_⟩
  · rw [card_erase_of_mem f,cj]
  rw [insert_erase f]
  exact no

#print axioms one_weight_cover
#print axioms mixed_load
#print axioms mixed_limits
#print axioms mixed_sharp
end PairBarrier.Data
