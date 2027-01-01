import PriceMask
import ContactSynchronise

/-!
The centre argument needs the degree condition and the guarded
double points. No upper bound on the number of double points is
needed when replacing a generator.
Research directed by Fernando Moreno Ruiz.
-/
namespace ContactPrice
open Finset Cobertura Seis Amplitud TripleCharge Positive
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z : Finset α} {k T a b t d m e z r : ℕ} {R : Lista α}

open ContactWeights CoverWeights Presion
variable {ω : α → ℚ} {μ δ : ℚ} {L W : Finset α}

theorem Safe.doubled (s : Safe H A I Z B C) (ha : A ∈ H) :
    doubles A B C ∈ doublesOf H A ∧ Disjoint (doubles A B C) I ∧
    Disjoint (doubles A B C) Z ∧ doubles A B C \ A = B ∩ C := by
  obtain ⟨⟨hb,hc,bi,ci,ba⟩,vz⟩ := s
  have n : Disjoint (A ∩ B) C := by
    refine disjoint_left.mpr fun x h xc => ?_
    obtain ⟨xa,xb⟩ := mem_inter.mp h
    exact disjoint_left.mp ba (mem_inter.mpr ⟨xb,xc⟩) xa
  refine ⟨⟨ha,B,hb,C,hc,n,rfl⟩,?_,?_,?_⟩
  · exact disjoint_union_left.mpr
      ⟨(bi.mono_left inter_subset_right).mono_right subset_union_left,
       (ci.mono_left inter_subset_right).mono_right subset_union_left⟩
  · refine disjoint_left.mpr fun x h xz => ?_
    have f := (disjoint_left.mp bi) (a:=x)
    have g := (disjoint_left.mp ci) (a:=x)
    have v := (disjoint_left.mp vz) (a:=x)
    simp only [doubles,guard,mem_union,mem_inter] at h f g v
    tauto
  ext x
  have := (disjoint_left.mp ba) (a:=x)
  simp only [mem_sdiff,mem_union,mem_inter,doubles] at this ⊢
  tauto

theorem same (one : Safe H A I Z B C) (two : Safe H A J Z D E)
    (ha : A ∈ H) (part : A ⊆ I ∪ J) :
    doubles A B C ∩ doubles A D E = B ∩ C ∩ (D ∩ E) := by
  obtain ⟨_,ui,_,eq⟩ := one.doubled ha
  obtain ⟨_,wj,_,eq'⟩ := two.doubled ha
  rw [← eq,← eq']
  ext x
  simp only [mem_sdiff,mem_inter]
  refine ⟨fun ⟨xu,xw⟩ => ?_,fun ⟨⟨p,_⟩,q,_⟩ => ⟨p,q⟩⟩
  have no : x ∉ A := fun xf => (mem_union.mp (part xf)).elim
    (disjoint_left.mp ui xu) (disjoint_left.mp wj xw)
  exact ⟨⟨xu,no⟩,xw,no⟩

theorem centreTest (h : Cover H W ω δ) (nn : 0 ≤ δ) (top : Top k W Z ω μ)
    (ha : A ∈ H) (part : A ⊆ I ∪ J) (two : Safe H A J Z D E) (hl : L ∈ centres H)
    (tax : (r : ℚ)+6*k*δ < Z.card+1) :
    Test H A I Z (positive ω (D ∩ E) ∩ L) (r-(L ∩ A).card) := by
  rintro _ ⟨B,C,one,rfl⟩
  obtain ⟨p,_,pz,_⟩ := one.doubled ha
  obtain ⟨q,_,qz,_⟩ := two.doubled ha
  have cost := doubleCost h p q top.sub pz qz
  rw [same one two ha part] at cost
  let U := positive ω (B ∩ C ∩ (D ∩ E))
  have sub : U ⊆ W \ Z := by
    intro x hx
    have bc := (mem_inter.mp (mem_filter.mp hx).1).1
    exact mem_sdiff.mpr ⟨h.inside B one.1.1 (mem_inter.mp bc).1,disjoint_left.mp one.2 bc⟩
  have away : Disjoint U A := disjoint_left.mpr fun _ hx =>
    disjoint_left.mp one.1.2.2.2.2 (mem_inter.mp (mem_filter.mp hx).1).1
  have pay := centreBound h nn top ha hl sub away cost
  have eq : U ∩ L = B ∩ C ∩ (positive ω (D ∩ E) ∩ L) := by
    ext x
    simp only [U,positive,mem_inter,mem_filter]
    tauto
  rw [← eq]
  by_contra! no
  have neg : ((U ∩ L).card : ℚ) + (L ∩ A).card + 1 ≤ r := by
    exact_mod_cast (show (U ∩ L).card + (L ∩ A).card + 1 ≤ r by omega)
  linarith only [pay,tax,neg]

#print axioms Safe.doubled
#print axioms same
#print axioms centreTest
end ContactPrice
