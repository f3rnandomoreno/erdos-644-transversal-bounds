import MassCentres

/-!
Test any finite intersection after choosing all four rows. The
positive set and all five inequalities refer to the same contact.
Research directed by Fernando Moreno Ruiz.
-/
namespace ManyContacts
open Finset Cobertura Seis Amplitud TripleCharge Positive ContactPrice ContactWeights CoverWeights Presion
variable {α β : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z L X Y : Finset α} {k T a b t d m e z r c : ℕ} {R S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ} {ι : Finset β} {L' D' : β → Finset α}

theorem shared (h : Cover H V ω δ) (nn : 0 ≤ δ) (top : Top k V Z ω μ)
    (ha : A ∈ H) (part : A ⊆ I ∪ J) (two : Safe H A J Z D E)
    (hl : ∀ i ∈ ι, L' i ∈ centres H)
    (cap : ∀ x ∈ Z, loadAt ι (fun i => L' i ∩ A) x ≤ 1)
    (tax : (r : ℚ)+(∑ i ∈ ι, ((L' i ∩ A).card : ℚ))+3*(ι.card+1:ℚ)*k*δ < Z.card+1) :
    Test H A I Z (common ι L' (positive ω (D ∩ E))) r := by
  rintro _ ⟨B,C,one,rfl⟩
  obtain ⟨p,_,pz,_⟩ := one.doubled ha
  obtain ⟨q,_,qz,_⟩ := two.doubled ha
  have cost := doubleCost h p q top.sub pz qz
  rw [same one two ha part] at cost
  let U := positive ω (B ∩ C ∩ (D ∩ E))
  have sub : U ⊆ V \ Z := by
    intro x hx
    have bc := (mem_inter.mp (mem_filter.mp hx).1).1
    exact mem_sdiff.mpr ⟨h.inside B one.1.1 (mem_inter.mp bc).1,disjoint_left.mp one.2 bc⟩
  have away : Disjoint U A := disjoint_left.mpr fun _ hx =>
    disjoint_left.mp one.1.2.2.2.2 (mem_inter.mp (mem_filter.mp hx).1).1

  have pay := centresPay h nn top ha sub away cost hl cap
  have eq : common ι L' U = B ∩ C ∩ common ι L' (positive ω (D ∩ E)) := by
    ext x
    simp only [U,positive,mem_inter,memCommon,mem_filter]
    tauto
  rw [← eq]
  by_contra! no
  have neg : ((common ι L' U).card : ℚ) + 1 ≤ r := by
    exact_mod_cast (show (common ι L' U).card + 1 ≤ r by omega)
  linarith only [pay,tax,neg]

theorem together (p : Chosen H A I J Z B C D E X Y k T a b)
    (part : A ⊆ I ∪ J) (ha : A ∈ H) (h : Cover H V ω δ) (nn : 0 ≤ δ)
    (top : Top k V Z ω μ) (hl : ∀ i ∈ ι, L' i ∈ centres H)
    (cap : ∀ x ∈ Z, loadAt ι (fun i => L' i ∩ A) x ≤ 1)
    (tax : (r : ℚ)+(∑ i ∈ ι, ((L' i ∩ A).card : ℚ))+3*(ι.card+1:ℚ)*k*δ < Z.card+1) :
    Costs B C (common ι L' (positive ω (D ∩ E))) Y a b (bill A B Z X).card r := by
  apply p.every _ (commonSub.trans (filter_subset _ _))
  exact shared h nn top ha part p.second hl cap tax

#print axioms shared
#print axioms together
end ManyContacts
