import PositiveSplit

/-!
Hold the first row fixed while varying its companion against an
arbitrary veto. Testing a single opposite intersection then forces
a price on this fixed row before any choice of its actual companion.
Research directed by Fernando Moreno Ruiz.
-/
namespace ContactPrice
open Finset Cobertura Seis Amplitud TripleCharge Positive
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z : Finset α} {k T a b t d m e z r : ℕ} {R : Lista α}

theorem fixFirst (hr : Resiste H (T+1)) (hb : B ∈ H) (bi : Disjoint B I)
    (room : I.card+(A ∩ B).card+t ≤ T) :
    Resiste {C | admissiblePair H A I B C} (t+1) := by
  intro Z s
  obtain ⟨C,hc,miss⟩ := hr (I ∪ (A ∩ B) ∪ Z)
    ((tresCard ..).trans_lt (by omega))
  obtain ⟨v,cz⟩ := disjoint_union_right.mp miss
  obtain ⟨ci,out⟩ := disjoint_union_right.mp v
  refine ⟨C,⟨hb,hc,bi,ci,?_⟩,cz⟩
  refine disjoint_left.mpr fun x hx xa => ?_
  obtain ⟨xb,xc⟩ := mem_inter.mp hx
  exact disjoint_left.mp out xc (mem_inter.mpr ⟨xa,xb⟩)

theorem rowPrice (hr : Resiste H (T+1)) (mn : Minima H R) (pos : 0 < (quad R).card)
    (ha : A ∈ H) (part : A ⊆ I ∪ J) (hb : B ∈ H) (bi : Disjoint B I)
    (room : I.card+(A ∩ B).card+t ≤ T) (v : V ∈ contacts H A J) :
    (quad R).card+t ≤ (B ∩ V).card := by
  obtain ⟨C,c,cap,_⟩ := prioridad (fixFirst hr hb bi room) (Subset.refl (B ∩ V))
  have p := contactsCross mn ha part
    (show B ∩ C ∈ contacts H A I from ⟨B,C,c,rfl⟩) v
  have eq : B ∩ C ∩ V = B ∩ V ∩ C := by
    ext x; simp only [mem_inter]; tauto
  rw [eq] at p
  omega

theorem displaced (hr : Resiste H (T+1)) (mn : Minima H R) (pos : 0 < (quad R).card)
    (ha : A ∈ H) (part : A ⊆ I ∪ J) (h : admissiblePair H A I B C)
    (room : I.card+(A ∩ C).card+t ≤ T) (v : V ∈ contacts H A J) :
    (quad R).card+t ≤ (C ∩ V).card :=
  rowPrice hr mn pos ha part h.2.1 h.2.2.2.1 room v

#print axioms fixFirst
#print axioms rowPrice
#print axioms displaced
end ContactPrice
