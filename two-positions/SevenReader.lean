import SevenBoundary
import TrimSharp

/-!
Sharp threshold and rigidity for the restricted model of the Plasma AI
family. The negative example uses the two-base completion in TrimSharp.
All universal quantifiers here are inside this model, not over families
with P₇. In particular, Good records the failure of P₇.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Seis Cobertura Amplitud Finset
variable {α : Type*} [DecidableEq α] {m T₀ : ℕ} (M : Data α m)
variable {W : Finset α}

/-- Exactly those load caps below 8m guarantee every two-position test. -/
theorem threshold_iff (good : M.Good W T₀) (p : ℕ) :
    (∀ R : Lista α, Corta (M.trim W) R → load R ≤ p →
     ∀ i j : Idx, i ≠ j → ∀ L : Finset (Finset α),
       (L : Set (Finset α)) ⊆ M.trim W → L.card ≤ 5 →
       Covered (insert (R i) (insert (R j) L))) ↔ p<8*m := by
  constructor
  · intro test
    by_contra! h
    obtain ⟨R,c,pay,_,i,j,ne,_,_,L,sub,size,no⟩ := M.trim_sharp good (.inl rfl)
    exact no (test R c (pay.le.trans h) i j ne L sub size.le)
  intro low R c pay i j _ L sub size
  exact M.trim_boundary_cover c.1 (lt_of_le_of_lt pay low) i j sub size

/-- The order i,j may be exchanged. With the reference first,
the other retained position must be one of the two base positions.
The four remaining positions of the old list are two copies each
of A and B. The two base positions cover the core. -/
theorem rigidity (R : Lista α) (rows : ∀ l, R l ∈ M.trim W)
    (low : load R ≤ 8*m) (i j : Idx) (L : Finset (Finset α))
    (sub : (L : Set (Finset α)) ⊆ M.trim W) (size : L.card≤5)
    (bad : ¬ Covered (insert (R i) (insert (R j) L))) :
    load R=8*m ∧ L.card=5 ∧ i≠j ∧ Corta (M.trim W) R ∧ (quad R).card=2*m ∧
    ∃ r b g : Idx, ((r=i ∧ b=j) ∨ (r=j ∧ b=i)) ∧
      (R r=M.A ∨ R r=M.B) ∧ M.Base (R b) ∧ M.Base (R g) ∧ b≠g ∧
      (∀ l, b≠l → g≠l → R l=M.A ∨ R l=M.B) ∧
      (copies R M.A).card=2 ∧ (copies R M.B).card=2 ∧
      R b ∪ R g=M.U ∧ quad R=R b ∩ R g ∧
      3*m ≤ (M.X ∩ R b).card ∧ 3*m ≤ (M.Y ∩ R b).card := by
  obtain ⟨cost,s,ne,k⟩ := M.trim_boundary_failure rows low sub size bad
  rcases k with ⟨ref,f,x,y,g,h⟩|⟨ref,f,x,y,g,h⟩
  · exact ⟨cost,s,ne,⟨rows,h.short.2⟩,h.count,i,j,g,.inl ⟨rfl,rfl⟩,ref,f,h.second,h.ne,
      h.rest,h.left,h.right,h.full,h.shared,x,y⟩
  exact ⟨cost,s,ne,⟨rows,h.short.2⟩,h.count,j,i,g,.inr ⟨rfl,rfl⟩,ref,f,h.second,h.ne,
    h.rest,h.left,h.right,h.full,h.shared,x,y⟩

#print axioms threshold_iff
#print axioms rigidity
end PairBarrier.Data
