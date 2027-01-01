import PriceInvoice

/-!
The four selected generators meet both the unweighted requirement
and every weighted centre test, with a single initial set Z and a
single veto priority. The centres are not fixed before the generators.
Research directed by Fernando Moreno Ruiz.
-/
namespace ContactPrice
open Finset Cobertura Seis Amplitud TripleCharge Positive
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z : Finset α} {k T a b t d m e z r : ℕ} {R : Lista α}

open ContactWeights CoverWeights Presion
variable {ω : α → ℚ} {μ δ : ℚ} {L W X Y : Finset α}

theorem Chosen.minimum (p : Chosen H A I J Z B C D E X Y k T a b)
    (part : A ⊆ I ∪ J) (ha : A ∈ H) (mn : Minima H R) :
    Costs B C (D ∩ E) Y a b (bill A B Z X).card (quad R).card := by
  apply p.every _ (Subset.refl _)
  rintro _ ⟨B',C',sf,rfl⟩
  apply contactsCross mn ha part
  · exact ⟨B',C',sf.basic,rfl⟩
  · exact ⟨D,E,p.second.basic,rfl⟩

theorem Chosen.centre (p : Chosen H A I J Z B C D E X Y k T a b)
    (part : A ⊆ I ∪ J) (ha : A ∈ H) (h : Cover H W ω δ) (nn : 0 ≤ δ)
    (top : Top k W Z ω μ) (hl : L ∈ centres H) (tax : (r : ℚ)+6*k*δ < Z.card+1) :
    Costs B C (positive ω (D ∩ E) ∩ L) Y a b (bill A B Z X).card (r-(L ∩ A).card) := by
  apply p.every _ (inter_subset_left.trans (filter_subset _ _))
  exact centreTest h nn top ha part p.second hl tax

theorem all (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (pk : 0 < k) (tk : T ≤ k) (h : Cover H W ω δ) (nn : 0 ≤ δ)
    (sz : z ≤ T) (mn : Minima H R) :
    ∃ Z : Finset α, Z.card = z ∧ ∃ μ : ℚ, Top k W Z ω μ ∧
     ∀ A ∈ H, ∀ I J : Finset α, I ∪ J = A → ∀ a b : ℕ,
      k+I.card+z+a ≤ 2*T → k+J.card+z+b ≤ 2*T →
       ∃ B, Row H A I Z B T a ∧ (A ∩ B).card ≤ k-T ∧
        ∀ X : Finset α, (bill A B Z X).card ≤ a →
         ∃ C, Safe H A I Z B C ∧ Disjoint (B ∩ C) X ∧
          ∀ Y : Finset α, Y.card ≤ b → ∃ D E,
            Chosen H A I J Z B C D E X Y k T a b ∧
            Costs B C (D ∩ E) Y a b (bill A B Z X).card (quad R).card ∧
            ∀ L ∈ centres H, ∀ r : ℕ, (r : ℚ)+6*k*δ < z+1 →
              Costs B C (positive ω (D ∩ E) ∩ L) Y a b (bill A B Z X).card
                (r-(L ∩ A).card) := by
  obtain ⟨Z,cz,μ,top⟩ := select h hr un pk sz tk
  refine ⟨Z,cz,μ,top,?_⟩
  intro A ha I J part a b l s
  rw [← cz] at l s
  obtain ⟨B,one,f,later⟩ := choose hp hr un ha tk part l s
  refine ⟨B,one,f,?_⟩
  intro X x
  obtain ⟨C,c,d,next⟩ := later X x
  refine ⟨C,c,d,?_⟩
  intro Y y
  obtain ⟨D,E,p⟩ := next Y y
  refine ⟨D,E,p,p.minimum part.ge ha mn,?_⟩
  intro L hl r tax
  rw [← cz] at tax
  exact p.centre part.ge ha h nn top hl tax

#print axioms Chosen.minimum
#print axioms Chosen.centre
#print axioms all
end ContactPrice
