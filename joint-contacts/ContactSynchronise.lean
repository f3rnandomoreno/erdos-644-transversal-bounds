import ContactCentres

/-!
The four actual replies chosen after two arbitrary vetoes have to
pay for every five-position centre, and for the live contact on at
least one side, simultaneously. The conclusion contains no weights,
and only the live alternative uses P₇.
-/
open Finset Cobertura Seis Amplitud TripleCharge CoverWeights Presion
namespace ContactWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {V Z U : Finset α} {k T z : ℕ} {R R₁ R₂ R₃ S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ}

open Positive
variable {B C D E F L P Q I J X Y : Finset α} {a b : ℕ}

private theorem realise (hp : P ∈ layer H k T F I F) :
    ∃ B C, admissiblePair H F (I ∩ F) B C ∧ P = B ∩ C := by
  have sm : P ∈ layer H k T F (I ∩ F) F := by
    obtain ⟨U,hu,ui,rfl⟩ := hp
    exact ⟨U,hu,ui.mono_right inter_subset_left,rfl⟩
  obtain ⟨B,hb,C,hc,bi,ci,bc,e,_⟩ := localPair sm inter_subset_right
  exact ⟨B,C,⟨hb,hc,bi,ci,bc⟩,e⟩

/-- A weight-free simultaneous obstruction at the prescribed integer level r. -/
def synchronised (H : Set (Finset α)) (k T a b r : ℕ) (F X Y : Finset α) : Prop :=
  ∃ I J B C D E : Finset α, I ∪ J = F ∧ k+I.card+a ≤ 2*T ∧ k+J.card+b ≤ 2*T ∧
    admissiblePair H F I B C ∧ admissiblePair H F J D E ∧
    Disjoint (B ∩ C) X ∧ Disjoint (D ∩ E) Y ∧
    (k+a < T+((B ∩ C) ∩ (D ∪ E)).card ∨ k+b < T+((D ∩ E) ∩ (B ∪ C)).card) ∧
    ∀ L ∈ centres H, r ≤ (L ∩ F).card + (((B ∩ C) ∩ (D ∩ E)) ∩ L).card

theorem synchronise {r : ℕ} (h : Cover H V ω δ) (nn : 0 ≤ δ)
    (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (pk : 0 < k) (tk : T ≤ k) (hf : F ∈ H) (sx : X.card ≤ a) (sy : Y.card ≤ b)
    (room : 3*k+2*z+a+b ≤ 4*T) (tax : (r : ℚ)+6*k*δ < z+1) :
    synchronised H k T a b r F X Y := by
  obtain ⟨Z,cz,μ,top⟩ := select h hr un pk (by omega : z ≤ T) tk
  obtain ⟨I,J,cov,zi,zj,ca,cb⟩ := requests (Z:=Z) (a:=a) (b:=b) (un F hf) tk (by omega)
  obtain ⟨P,np,px⟩ := layerResist (S:=F) hr un tk ca hf X (by omega)
  obtain ⟨Q,nq,qy⟩ := layerResist (S:=F) hr un tk cb hf Y (by omega)
  obtain ⟨B,C,bc,rfl⟩ := realise np
  obtain ⟨D,E,de,rfl⟩ := realise nq
  have cut : (I ∩ F) ∪ (J ∩ F) = F := by rw [← union_inter_distrib_right,inter_eq_right.mpr cov]
  have i := card_le_card (inter_subset_left : I ∩ F ⊆ I)
  have j := card_le_card (inter_subset_left : J ∩ F ⊆ J)
  refine ⟨_,_,B,C,D,E,cut,by omega,by omega,bc,de,px,qy,?_,?_⟩
  · have := live hp hr hf cut.ge bc de
    omega
  intro L hl
  have pay := centreCross h nn top hf hl cov zi zj np nq
  rw [cz] at pay
  have sm : ((positive ω ((B ∩ C) ∩ (D ∩ E)) ∩ L).card : ℚ) ≤
      (((B ∩ C) ∩ (D ∩ E)) ∩ L).card :=
    Nat.cast_le.mpr (card_le_card (inter_subset_inter (filter_subset _ _) (Subset.refl _)))
  by_contra! no
  have neg : ((L ∩ F).card : ℚ) + (((B ∩ C) ∩ (D ∩ E)) ∩ L).card + 1 ≤ r :=
    by exact_mod_cast no
  linarith only [pay,sm,tax,neg]

#print axioms synchronise
end ContactWeights
