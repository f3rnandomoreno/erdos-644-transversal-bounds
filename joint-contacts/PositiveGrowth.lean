import PositiveFour
import SharpSlope
import ProjectionIteration

/-! Extending a pair and retaining an anchor while growing the exterior.
Research directed by Fernando Moreno Ruiz. -/
open Finset Cobertura Seis Amplitud TripleCharge
namespace Positive
variable {α : Type*} [DecidableEq α] {H G : Set (Finset α)}
variable {A B C D E F P L J Z W Q V U I X Y : Finset α} {k T t r q a b d m : ℕ} {R : Lista α}

open ExteriorGrowth
variable {ρ : ℕ}

private theorem nextSmall (hr : Resiste H (T+1)) (ka : A.card=k) (rk : k=4*d+m)
    (bud : T=3*d+m) (wa : W ⊆ A) (small : W.card ≤ T) :
    ∃ C ∈ H, (A ∩ C).card ≤ d ∧ Disjoint W C := by
  obtain ⟨C,hc,low,no⟩ := prioridad hr wa
  rw [ka] at low
  exact ⟨C,hc,by omega,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩

private theorem sep (h : Disjoint (A ∩ B) C) : separate A B C := by
  refine disjoint_left.mpr fun _ x a => ?_
  obtain ⟨b,c⟩ := mem_inter.mp x
  exact disjoint_left.mp h (mem_inter.mpr ⟨a,b⟩) c

theorem narrowExtension (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (mn : Minima H R) (pos : 0 < (quad R).card)
    (rk : k=4*d+m) (bud : T=3*d+m) (slack : (quad R).card+ρ=3*d)
    (ha : A∈H) (hb : B∈H) (far : (A∩B).card ≤ d) :
    ∃ C∈H,∃ D∈H,∃ E∈H, (A∩C).card≤d ∧ (A∩D).card≤d ∧ (A∩E).card≤d ∧
      separate A B C ∧ separate A B D ∧ separate A B E ∧
      separate A C D ∧ separate A C E ∧ separate A D E ∧
      2*(quad R).card+2*m+2*(d-(A∩B).card) ≤ 2*(B ∩ C ∩ D ∩ E).card+ρ := by
  obtain ⟨C,hc,c,bc⟩ := nextSmall hr (un A ha) rk bud (W:=A ∩ B) inter_subset_left (by omega)
  obtain ⟨D,hd,h,dc⟩ := nextSmall hr (un A ha) rk bud (W:=A ∩ B ∪ A ∩ C)
    (union_subset inter_subset_left inter_subset_left) (by have := card_union_le (A ∩ B) (A ∩ C); omega)
  obtain ⟨E,he,e,ec⟩ := nextSmall hr (un A ha) rk bud (W:=A ∩ B ∪ A ∩ C ∪ A ∩ D)
    (union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left)
    (by have := tresCard (A ∩ B) (A ∩ C) (A ∩ D); omega)
  obtain ⟨bd,cd⟩ := disjoint_union_left.mp dc
  obtain ⟨abce,de⟩ := disjoint_union_left.mp ec
  obtain ⟨be,ce⟩ := disjoint_union_left.mp abce
  exact ⟨C,hc,D,hd,E,he,c,h,e,sep bc,sep bd,sep be,sep cd,sep ce,sep de,
    fourGain (δ:=d-(A ∩ B).card) hr un mn pos ha hb hc hd he (sep bc) (sep bd)
      (sep be) (sep cd) (sep ce) (sep de) rk bud slack (by omega)⟩

theorem anchorCost (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (mn : Minima H R) (pos : 0 < (quad R).card)
    (rk : k=4*d+m) (bud : T=3*d+m) (slack : (quad R).card+ρ=3*d) (hi : ρ ≤ d) (cost : m ≤ 2*d+1)
    (ha : A ∈ H) (hb : B ∈ H) (far : (A ∩ B).card ≤ d)
    (wb : W ⊆ B) (wa : Disjoint W A) {G : Finset α} (hg : G ∈ H) (miss : Disjoint G W) :
    2*d+2*W.card+m ≤ 2*(A ∩ G).card + 2*ρ + 1 := by
  have core := card_le_card (inter_subset_left : A ∩ B ∩ G ⊆ A ∩ B)
  have charge := SharpSlope.triple hp hr un (by omega) (by omega) mn pos
    (by omega : k+(A ∩ B ∩ G).card ≤ (quad R).card + T) ha hb hg (by omega)
  have sub : (A ∪ G) ∪ W ⊆ A ∪ B ∪ G := by
    intro x hx
    have := @wb x
    simp only [mem_union] at hx ⊢
    tauto
  have lim := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨wa.symm,miss⟩)] at lim
  have ag := card_union_add_card_inter A G
  rw [un _ ha,un _ hg] at ag
  omega

theorem sharedGrowth (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (mn : Minima H R) (pos : 0 < (quad R).card)
    (rk : k=4*d+m) (bud : T=3*d+m) (slack : (quad R).card+ρ=3*d) (hi : ρ ≤ d)
    (margin : 2 ≤ m) (room : 31*m ≤ k+23)
    (ha : A ∈ H) (hb : B ∈ H) (far : (A ∩ B).card ≤ d)
    (wb : W ⊆ B) (wa : Disjoint W A) (sz : W.card + 2*m ≤ d+2)
    (start : k+T ≤ Y.card) (wy : W ⊆ Y) (j : ℕ) :
    ∃ V : Finset (Finset α), V.card ≤ j ∧
      (∀ G ∈ V, G ∈ H ∧ Disjoint G W ∧ 2*d+2*W.card+m ≤ 2*(A ∩ G).card + 2*ρ+1) ∧
      4^j*gap k T m (Y ∪ V.biUnion id) ≤ 3^j*gap k T m Y := by
  obtain ⟨V,vc,mem,score⟩ := grow hp hr un (by omega) margin start wy (by omega) (by omega) j
  refine ⟨V,vc,?_,score⟩
  intro G hg
  obtain ⟨g,miss⟩ := mem G hg
  exact ⟨g,miss,anchorCost hp hr un mn pos rk bud slack hi (by omega) ha hb far wb wa g miss⟩

#print axioms narrowExtension
#print axioms anchorCost
#print axioms sharedGrowth
end Positive
