import PositiveProjection

/-!
Prescribe any small support S and any two first rows. A partition into
two requests gives two families of *exterior* double sets with a common
lower bound on transversal numbers, cross-intersecting in at least q.
When the support is itself the first row, the two outside doubles are
ordinary intersections of two other original rows.
-/
open Finset Cobertura Seis Amplitud TripleCharge
namespace Positive
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E S Z J U V P Q : Finset α} {k T t r q : ℕ} {R : Lista α}

def layer (H : Set (Finset α)) (k T : ℕ) (S Z A : Finset α) : Set (Finset α) :=
  {U | ∃ P ∈ thin H k T A, Disjoint P Z ∧ U = P \ S}

theorem layerResist (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (s : k+Z.card+t ≤ 2*T) (ha : A ∈ H) :
    Resiste (layer H k T S Z A) (t+1) := by
  intro W w
  have cap := card_union_le Z W
  obtain ⟨P,hp,miss⟩ := thinResistance hr un tk (r:=Z.card+t)
    (by omega) ha (Z ∪ W) (by omega)
  obtain ⟨pz,pw⟩ := disjoint_union_right.mp miss
  exact ⟨_,⟨P,hp,pz,rfl⟩,pw.mono_left sdiff_subset⟩

theorem layerCross (mn : Minima H R) (sub : S ⊆ Z ∪ J)
    (hu : U ∈ layer H k T S Z A) (hv : V ∈ layer H k T S J D) :
    (quad R).card ≤ (U ∩ V).card := by
  obtain ⟨P,hp,pz,rfl⟩ := hu
  obtain ⟨Q,hq,qj,rfl⟩ := hv
  apply (selfCross mn hp.1 hq.1).trans
  apply card_le_card
  intro x hx
  obtain ⟨xp,xq⟩ := mem_inter.mp hx
  have ns : x ∉ S := fun xs => (mem_union.mp (sub xs)).elim
    (disjoint_left.mp pz xp) (disjoint_left.mp qj xq)
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨xp,ns⟩,mem_sdiff.mpr ⟨xq,ns⟩⟩

theorem layerFloor (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (mn : Minima H R) (pos : 0 < (quad R).card)
    (sub : S ⊆ Z ∪ J) (s : k+J.card+t ≤ 2*T)
    (hu : U ∈ layer H k T S Z A) : (quad R).card + t ≤ U.card := by
  obtain ⟨A',ha,_⟩ := hr ∅ (by simp)
  obtain ⟨V,hv,uv,_⟩ := prioridad (layerResist (S:=S) hr un tk s ha) (Subset.refl U)
  have := layerCross mn sub hu hv
  omega

/-- S need not be a row or a subset of a row. Its partition is chosen
before both anchors and the two anchors need not agree. -/
theorem layers (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (mn : Minima H R)
    (s : 2*k+S.card+2*t ≤ 4*T) :
    ∃ Z J : Finset α, Z ∪ J = S ∧ Disjoint Z J ∧
      (∀ A ∈ H, Resiste (layer H k T S Z A) (t+1) ∧
        Resiste (layer H k T S J A) (t+1)) ∧
      (∀ A D U V, U ∈ layer H k T S Z A → V ∈ layer H k T S J D →
        (quad R).card ≤ (U ∩ V).card) := by
  obtain ⟨Z,z,cz⟩ := parte S (n:=S.card/2) (by omega)
  let J := S \ Z
  have cj : J.card + Z.card = S.card := card_sdiff_add_card_eq_card z
  have eq : Z ∪ J = S := union_sdiff_of_subset z
  refine ⟨Z,J,eq,sdiff_disjoint.symm,?_,?_⟩
  · intro A ha
    exact ⟨layerResist hr un tk (by omega) ha,layerResist hr un tk (by omega) ha⟩
  intro A D U V hu hv
  exact layerCross mn eq.ge hu hv

theorem localPair (hu : U ∈ layer H k T A Z A) (za : Z ⊆ A) :
    ∃ B ∈ H, ∃ C ∈ H, Disjoint B Z ∧ Disjoint C Z ∧
      Disjoint (B ∩ C) A ∧ U = B ∩ C ∧ (A ∩ B).card + (A ∩ C).card ≤ 2*k-T := by
  obtain ⟨P,hp,pz,rfl⟩ := hu
  obtain ⟨⟨_,B,hb,C,hc,miss,rfl⟩,sz⟩ := hp
  have bz : Disjoint B Z := disjoint_left.mpr fun x xb xz =>
    disjoint_left.mp pz (mem_union_left _ (mem_inter.mpr ⟨za xz,xb⟩)) xz
  have cz : Disjoint C Z := disjoint_left.mpr fun x xc xz =>
    disjoint_left.mp pz (mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ (za xz),xc⟩)) xz
  have bc : Disjoint (B ∩ C) A := by
    refine disjoint_left.mpr fun x h xa => ?_
    obtain ⟨xb,xc⟩ := mem_inter.mp h
    exact disjoint_left.mp miss (mem_inter.mpr ⟨xa,xb⟩) xc
  refine ⟨B,hb,C,hc,bz,cz,bc,?_,?_⟩
  · ext x
    have := (disjoint_left.mp bc) (a:=x)
    simp only [mem_sdiff,mem_union,mem_inter,doubles] at this ⊢
    tauto
  have dis : Disjoint (A ∩ B) ((A ∪ B) ∩ C) := miss.mono_right inter_subset_right
  unfold doubles at sz
  rw [card_union_of_disjoint dis] at sz
  have := card_le_card (show A ∩ C ⊆ (A ∪ B) ∩ C from
    inter_subset_inter subset_union_left (Subset.refl _))
  omega

#print axioms layerResist
#print axioms layerCross
#print axioms layerFloor
#print axioms layers
#print axioms localPair
end Positive
