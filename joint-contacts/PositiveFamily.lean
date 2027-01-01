import TripleCharge

/-!
The family of triple sets of five-row lists of maximum degree three.
It is defined without choosing a minimum, a bound on the transversal
number or a particular anchor.
-/
open Finset Cobertura Seis Amplitud
namespace Positive
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F L : Finset α} {R : Lista α}

def five (A B C D E : Finset α) (x : α) := grado A B C D x + ind E x

def centres (H : Set (Finset α)) : Set (Finset α) :=
  {L | ∃ A ∈ H, ∃ B ∈ H, ∃ C ∈ H, ∃ D ∈ H, ∃ E ∈ H,
    (∀ x, five A B C D E x ≤ 3) ∧ (∀ x, x ∈ L ↔ five A B C D E x = 3)}

/-- Every member of the second family meets every original row at least
as many times as the six-position minimum. -/
theorem cross (mn : Minima H R) (hL : L ∈ centres H) (hf : F ∈ H) :
    (quad R).card ≤ (L ∩ F).card := by
  obtain ⟨A,ha,B,hb,C,hc,D,hd,E,he,cap,eq⟩ := hL
  have good : Corta H (lista A B C D E F) := by
    constructor
    · intro i
      unfold lista
      split <;> assumption
    intro x
    rw [seisFilas]
    change five A B C D E x + ind F x ≤ 4
    have := cap x
    unfold ind
    split <;> omega
  apply (mn.2 _ good).trans
  apply card_le_card
  intro x hx
  have j := es_quad.mp hx
  rw [seisFilas] at j
  change five A B C D E x + ind F x = 4 at j
  rw [mem_inter,eq]
  have := cap x
  unfold ind at j
  split at j <;> grind

/-- Zero is equivalent to a disjoint pair across the two families. -/
theorem zero (mn : Minima H R) :
    (quad R).card = 0 ↔ ∃ L ∈ centres H, ∃ F ∈ H, Disjoint L F := by
  constructor
  · intro z
    let L := (base R).filter (fun x => five (R 0) (R 1) (R 2) (R 3) (R 4) x = 3)
    have eqR : lista (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) = R := by
      funext i
      fin_cases i <;> rfl
    have data (x : α) : (occ R x).card = five (R 0) (R 1) (R 2) (R 3) (R 4) x + ind (R 5) x ∧
        (occ R x).card ≤ 3 := by
      have j := seisFilas (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) x
      rw [eqR] at j
      refine ⟨j,?_⟩
      have ne : (occ R x).card ≠ 4 := fun e => by
        have h := es_quad.mpr e
        rw [card_eq_zero.mp z] at h
        exact notMem_empty x h
      have := mn.1.2 x
      omega
    have h := mn.1.1
    refine ⟨L,⟨R 0,h 0,R 1,h 1,R 2,h 2,R 3,h 3,R 4,h 4,?_,?_⟩,R 5,h 5,?_⟩
    · intro x
      have := data x
      omega
    · intro x
      simp only [L,mem_filter]
      exact ⟨And.right,fun e => ⟨en_base (by have := data x; omega),e⟩⟩
    · apply disjoint_left.mpr
      intro x hx hxF
      have h5 := (mem_filter.mp hx).2
      obtain ⟨u,v⟩ := data x
      rw [h5,show ind (R 5) x = 1 by simp [ind,hxF]] at u
      omega
  · rintro ⟨L,hl,F,hf,dis⟩
    have pay := cross mn hl hf
    rw [disjoint_iff_inter_eq_empty.mp dis,card_empty] at pay
    exact Nat.eq_zero_of_le_zero pay

#print axioms cross
#print axioms zero
end Positive
