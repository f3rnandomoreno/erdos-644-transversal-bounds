import GeneralCharge

/-!
A five-row cost obtained by deleting the third anchor. There is no
upper bound on the fourth row or on the ambient ground set.
Fernando Moreno Ruiz, project lead.
-/

namespace FiveCost
open Finset Cobertura Seis Amplitud CrossTraces
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D F G Z Y : Finset α} {K : Frame α} {R : Lista α} {k T : ℕ}

/-- Whenever the old quadruples number less than the global minimum,
we must pay for a further reply even after taking out the high points. -/
theorem budget (hr : Resiste H (T+1)) (mn : Minima H R) (rows : K.In H)
    (small : K.core.card < (quad R).card) (d : D ∈ H) (safe : Disjoint D K.high) :
    (quad R).card + T ≤ K.core.card + (K.high ∪ (D ∩ K.doubles)).card := by
  have pay := must_touch hr mn rows small d safe
  have sep : Disjoint K.high (D ∩ K.doubles) := by
    refine disjoint_left.mpr ?_
    intro x h hx
    have := high_mem.mp h
    have := doubles_mem.mp (mem_inter.mp hx).2
    omega
  rw [card_union_of_disjoint sep]
  omega

/-- After A,B,D,F,G have been chosen, the common points of F and G
inside A or B pay for every unit of the deficit left by the two other
terms. No condition on A ∩ B ∩ D or on the size of the rows is needed. -/
theorem fine (hr : Resiste H (T+1)) (mn : Minima H R)
    (a : A ∈ H) (b : B ∈ H) (d : D ∈ H) (f : F ∈ H) (g : G ∈ H)
    (df : Disjoint F (D ∩ (A ∪ B))) (dg : Disjoint G (D ∩ (A ∪ B)))
    (small : (A ∩ B ∩ F ∩ G).card < (quad R).card) :
    (quad R).card + T ≤ ((A ∩ B) ∩ (D ∪ F ∪ G)).card + (D ∩ F ∩ G).card + (F ∩ G ∩ (A ∪ B)).card := by
  let K : Frame α := ⟨A,B,F,G⟩
  let E := F ∩ G ∩ (A ∪ B)
  let P := (A ∩ B) ∩ (D ∪ F ∪ G)
  have rows : K.In H := ⟨a,b,f,g⟩
  have points (x : α) : K.deg x = ind A x + ind B x + ind F x + ind G x := rfl
  have demote {x : α} (xd : x ∈ D) (xu : x ∈ A ∨ x ∈ B) :
      x ∉ F ∧ x ∉ G := by
    have hx := mem_inter.mpr ⟨xd,mem_union.mpr xu⟩
    exact ⟨disjoint_left.mp df.symm hx,disjoint_left.mp dg.symm hx⟩
  have safe : Disjoint D K.high := by
    refine disjoint_left.mpr ?_
    intro x xd hx
    have both := demote xd
    rw [high_mem,points] at hx
    unfold ind at hx
    split_ifs at hx <;> grind
  have core : K.core = A ∩ B ∩ F ∩ G := by
    ext x
    simp only [core_mem,points,mem_inter,ind]
    split_ifs <;> grind
  have pay := budget hr mn rows (by rw [core]; exact small) d safe
  have sub : K.high ∪ (D ∩ K.doubles) ⊆ (P ∪ E) ∪ (D ∩ F ∩ G) := by
    intro x hx
    have low : x ∈ D → x ∈ A ∨ x ∈ B → x ∉ F ∧ x ∉ G := fun h => demote h
    simp only [P,E,mem_union,mem_inter,high_mem,doubles_mem,points,ind] at hx ⊢
    split_ifs at hx <;> grind
  have both : P ∩ E = K.core := by
    rw [core]
    ext x
    simp only [P,E,mem_inter,mem_union]
    grind
  have h := (card_le_card sub).trans (card_union_le _ _)
  have size := card_union_add_card_inter P E
  rw [both] at size
  change (quad R).card + T ≤ P.card + (D ∩ F ∩ G).card + E.card
  omega

/-- A coarser bound needing only the size of the first overlap. -/
theorem five (hr : Resiste H (T+1)) (mn : Minima H R)
    (a : A ∈ H) (b : B ∈ H) (d : D ∈ H) (f : F ∈ H) (g : G ∈ H)
    (df : Disjoint F (D ∩ (A ∪ B))) (dg : Disjoint G (D ∩ (A ∪ B)))
    (small : (A ∩ B ∩ F ∩ G).card < (quad R).card) :
    (quad R).card + T ≤ (A ∩ B).card + (D ∩ F ∩ G).card + (F ∩ G ∩ (A ∪ B)).card := by
  have := fine hr mn a b d f g df dg small
  have lim := card_le_card (show (A ∩ B) ∩ (D ∪ F ∪ G) ⊆ A ∩ B from inter_subset_left)
  omega

#print axioms budget
#print axioms fine
#print axioms five
end FiveCost
