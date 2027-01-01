import ReviewOverlap

/- Replacing a single special petal by twenty m of the distinguished
points preserves all conditions of the original palette.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Palette
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ} (P : Palette α m)
variable {W B X : Finset α} {x : α → α}

theorem modify (sep : P.Separate) (wu : W ⊆ P.U) (cw : W.card=108*m+1)
    (aw : P.A 0 ⊆ W) (hx : ∀ i ∈ P.A 0, x i ∈ P.petal (W.erase i))
    (sub : X ⊆ (P.A 0).image x) (xu : Disjoint X P.U) (cx : X.card=20*m) :
    ∃ Q : Palette α m, Q.U=P.U ∧ Q.A=P.A ∧ Q.petal=P.revised X := by
  have pos := P.pos
  have special (i : Idx) : Disjoint (P.petal (P.A i)) X := by
    by_contra no
    obtain ⟨j,hj,b⟩ := P.classified sep wu hx sub (P.incl i) no
    have := P.half i
    rw [b,card_erase_of_mem (aw hj)] at this
    omega
  have dis : ∀ S, Valid m P.U P.A S → Disjoint (P.revised X S) P.U := by
    intro S h
    unfold revised
    split
    · exact xu
    exact P.dis S h
  have total : ∀ S, Valid m P.U P.A S → (P.revised X S).card + S.card=120*m := by
    intro S h
    unfold revised
    split
    · rename_i eq
      rw [eq,P.half]
      omega
    exact P.total S h
  have six : ∀ i j, i ≠ j → Disjoint (P.revised X (P.A i)) (P.revised X (P.A j)) := by
    intro i j ij
    have ne : P.A i ≠ P.A j := by
      intro eq
      have := P.dist i j ij
      rw [eq,union_idempotent,P.half] at this
      omega
    unfold revised
    split <;> split
    · exact (ne (by rename_i a b; exact a.trans b.symm)).elim
    · exact (special j).symm
    · exact special i
    exact P.six i j ij
  have swap : ∀ R ⊆ P.U, R.card+1=108*m → ∀ i ∈ P.U \ R, ∀ j ∈ P.U \ R, i ≠ j →
    Disjoint (P.revised X (insert i R)) (P.revised X (insert j R)) := by
    intro R ru cr i hi j hj ne
    have diff (a : α) (ha : a ∈ P.U \ R) : insert a R ≠ P.A 0 := by
      intro eq
      have := P.half 0
      rw [← eq,card_insert_of_notMem (mem_sdiff.mp ha).2] at this
      omega
    rw [revised,ite_eq_right (diff i hi),revised,ite_eq_right (diff j hj)]
    exact P.swap R ru cr i hi j hj ne
  exact ⟨⟨pos,P.U,P.A,P.revised X,P.size,P.incl,P.half,P.dist,P.degree,dis,total,six,
    swap,P.revised_tags sep wu aw hx sub⟩,rfl,rfl,rfl⟩

#print axioms modify
end Escape.Palette
