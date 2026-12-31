import SevenShape

/-!
End-to-end classification of a failed two-position test at or below
load 8m. No minimum condition or degree cap is assumed.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Seis Cobertura Amplitud Finset
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {R : Lista α} {i j : Idx} {F D Z : Finset α} {L : Finset (Finset α)}

def Oriented (R : Lista α) (i j : Idx) : Prop :=
  (R i=M.A ∨ R i=M.B) ∧ M.Base (R j) ∧
  3*m ≤ (M.X ∩ R j).card ∧ 3*m ≤ (M.Y ∩ R j).card ∧
  ∃ t, M.AtEight R j t

private theorem mixed_failure (rows : ∀ l, R l ∈ M.family)
    (low : load R ≤ 8*m) (ref : R i=M.A ∨ R i=M.B) (b : M.Base (R j))
    (sub : (L : Set (Finset α)) ⊆ M.family) (size : L.card≤5)
    (bad : ¬ Covered (insert (R i) (insert (R j) L))) :
    M.Oriented R i j := by
  have two : ∃ t, j≠t ∧ M.Base (R t) := by
    by_contra! no
    have other (t : Idx) (tj : t≠j) : R t=M.A ∨ R t=M.B :=
      (rows t).imp_right (fun v => v.resolve_right (no t tj.symm))
    have := M.pos
    exact bad (M.one_weight_cover b other (by omega) ref sub size)
  obtain ⟨t,jt,c⟩ := two
  have w := M.width_ref ref b sub size bad
  exact ⟨ref,b,w.1,w.2,t,M.at_eight rows low jt b c w⟩

private theorem refs_covered (ref : R i=M.A ∨ R i=M.B) (ref' : R j=M.A ∨ R j=M.B)
    (sub : (L : Set (Finset α)) ⊆ M.family) (size : L.card≤5) :
    Covered (insert (R i) (insert (R j) L)) := by
  have incl : (↑(insert (R i) (insert (R j) L)) : Set (Finset α)) ⊆ M.family := by
    intro G g
    simp only [mem_coe,mem_insert] at g
    rcases g with rfl|rfl|gl
    · exact ref.elim (fun h => h.symm ▸ M.memA) (fun h => h.symm ▸ M.memB)
    · exact ref'.elim (fun h => h.symm ▸ M.memA) (fun h => h.symm ▸ M.memB)
    exact sub gl
  by_cases eq : R i=R j
  · apply M.six _ incl
    rw [eq,insert_idem]
    exact (card_insert_le _ _).trans (by omega)
  apply M.anchored incl
  · have := card_insert_le (R i) (insert (R j) L)
    have := card_insert_le (R j) L
    omega
  all_goals simp only [mem_insert]; grind

theorem boundary_failure (rows : ∀ l, R l ∈ M.family)
    (low : load R ≤ 8*m)
    (sub : (L : Set (Finset α)) ⊆ M.family) (size : L.card≤5)
    (bad : ¬ Covered (insert (R i) (insert (R j) L))) :
    load R=8*m ∧ L.card=5 ∧ i≠j ∧
    (M.Oriented R i j ∨ M.Oriented R j i) := by
  have orient : M.Oriented R i j ∨ M.Oriented R j i := by
    by_cases bi : M.Base (R i)
    · by_cases bj : M.Base (R j)
      · exact (bad (M.retain_bases rows low bi bj sub size)).elim
      have ref := (rows j).imp_right (fun h => h.resolve_right bj)
      exact .inr (M.mixed_failure rows low ref bi sub size (by rw [insert_comm]; exact bad))
    have ref := (rows i).imp_right (fun h => h.resolve_right bi)
    by_cases bj : M.Base (R j)
    · exact .inl (M.mixed_failure rows low ref bj sub size bad)
    exact (bad (M.refs_covered ref ((rows j).imp_right (fun h => h.resolve_right bj)) sub size)).elim
  have pay : load R=8*m := by
    rcases orient with ⟨_,_,_,_,_,h⟩|⟨_,_,_,_,_,h⟩ <;> exact h.pay
  have incl : (↑(insert (R i) (insert (R j) L)) : Set (Finset α)) ⊆ M.family := by
    intro F v
    rcases mem_insert.mp v with rfl|v
    · exact rows i
    rcases mem_insert.mp v with rfl|v
    · exact rows j
    exact sub v
  have many : 6 < (insert (R i) (insert (R j) L)).card :=
    lt_of_not_ge (fun c => bad (M.six _ incl c))
  have := card_insert_le (R i) (insert (R j) L)
  have := card_insert_le (R j) L
  refine ⟨pay,by omega,?_,orient⟩
  intro eq
  rw [eq,insert_idem] at many
  omega

theorem trim_boundary_failure (rows : ∀ l, R l ∈ M.trim Z)
    (low : load R ≤ 8*m)
    (sub : (L : Set (Finset α)) ⊆ M.trim Z) (size : L.card≤5)
    (bad : ¬ Covered (insert (R i) (insert (R j) L))) :
    load R=8*m ∧ L.card=5 ∧ i≠j ∧
    (M.Oriented R i j ∨ M.Oriented R j i) :=
  M.boundary_failure (fun l => (rows l).1) low (fun _ q => (sub q).1) size bad

theorem boundary_cover (rows : ∀ l, R l ∈ M.family)
    (low : load R < 8*m) (i j : Idx)
    (sub : (L : Set (Finset α)) ⊆ M.family) (size : L.card≤5) :
    Covered (insert (R i) (insert (R j) L)) := by
  by_contra no
  exact low.ne (M.boundary_failure rows low.le sub size no).1

theorem trim_boundary_cover (rows : ∀ l, R l ∈ M.trim Z)
    (low : load R < 8*m) (i j : Idx)
    (sub : (L : Set (Finset α)) ⊆ M.trim Z) (size : L.card≤5) :
    Covered (insert (R i) (insert (R j) L)) :=
  M.boundary_cover (fun l => (rows l).1) low i j (fun _ q => (sub q).1) size

#print axioms boundary_failure
#print axioms trim_boundary_failure
#print axioms boundary_cover
#print axioms trim_boundary_cover
end PairBarrier.Data
