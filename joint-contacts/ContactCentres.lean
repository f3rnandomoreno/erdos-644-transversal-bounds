import ContactFive
/-!
One global top set fixes a pair of request families for every row and
every split of the budget. The crossing is inside every five-position
centre with a small intersection with that row. The two anchors are
arbitrary, may coincide with the row, and may differ from one another.
-/
open Finset Cobertura Seis Amplitud TripleCharge CoverWeights Presion
namespace ContactWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {V Z U : Finset α} {k T z : ℕ} {R R₁ R₂ R₃ S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ}

open Positive
variable {A D F L P Q I J : Finset α} {a b : ℕ}

theorem centreCross (h : Cover H V ω δ) (nn : 0 ≤ δ) (top : Top k V Z ω μ)
    (hf : F ∈ H) (hl : L ∈ centres H) (cov : F ⊆ I ∪ J) (zi : Z ⊆ I) (zj : Z ⊆ J)
    (hp : P ∈ layer H k T F I A) (hq : Q ∈ layer H k T F J D) :
    (Z.card : ℚ) ≤ (positive ω (P ∩ Q) ∩ L).card + (L ∩ F).card + 6*k*δ := by
  obtain ⟨U,hu,ui,rfl⟩ := hp
  obtain ⟨W,hw,wj,rfl⟩ := hq
  have eq : (U \ F) ∩ (W \ F) = U ∩ W := by
    ext x
    simp only [mem_sdiff,mem_inter]
    refine ⟨fun ⟨⟨p,_⟩,q,_⟩ => ⟨p,q⟩,?_⟩
    rintro ⟨xu,xw⟩
    have no : x ∉ F := fun xf => (mem_union.mp (cov xf)).elim
      (disjoint_left.mp ui xu) (disjoint_left.mp wj xw)
    exact ⟨⟨xu,no⟩,xw,no⟩
  have cost := doubleCost h hu.1 hw.1 top.sub (ui.mono_right zi) (wj.mono_right zj)
  have uv : U ⊆ V := by
    obtain ⟨ha,B,hb,C,hc,_,rfl⟩ := hu.1
    exact union_subset (inter_subset_left.trans (h.inside A ha))
      (inter_subset_right.trans (h.inside C hc))
  refine centreBound h nn top hf hl ?_ ?_ (by rw [eq]; exact cost)
  · intro x hx
    have xu := (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hx).1).1).1
    exact mem_sdiff.mpr ⟨uv xu,disjoint_left.mp (ui.mono_right zi) xu⟩
  · exact disjoint_left.mpr fun _ hx => (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hx).1).1).2

theorem requests (kf : F.card = k) (tk : T ≤ k) (room : 3*k+2*Z.card+a+b ≤ 4*T) :
    ∃ I J : Finset α, F ⊆ I ∪ J ∧ Z ⊆ I ∧ Z ⊆ J ∧
      k+I.card+a ≤ 2*T ∧ k+J.card+b ≤ 2*T := by
  obtain ⟨X,xf,cx⟩ := exists_subset_card_eq (s:=F) (n:=2*T-k-Z.card-a) (by omega)
  refine ⟨Z ∪ X,Z ∪ (F \ X),?_,subset_union_left,subset_union_left,?_,?_⟩
  · intro x hx
    by_cases tx : x ∈ X
    · exact mem_union_left _ (mem_union_right _ tx)
    exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hx,tx⟩))
  · have := card_union_le Z X
    omega
  have := card_union_le Z (F \ X)
  have := card_sdiff_of_subset xf
  omega

theorem allCentres (h : Cover H V ω δ) (nn : 0 ≤ δ)
    (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (pk : 0 < k) (tk : T ≤ k) (zt : z ≤ T) :
    ∃ Z : Finset α, Z.card = z ∧ ∀ F ∈ H, ∀ a b : ℕ, 3*k+2*z+a+b ≤ 4*T →
      ∃ I J : Finset α, F ⊆ I ∪ J ∧ Z ⊆ I ∧ Z ⊆ J ∧
      (∀ A ∈ H, Resiste (layer H k T F I A) (a+1) ∧ Resiste (layer H k T F J A) (b+1)) ∧
      ∀ A D P Q, P ∈ layer H k T F I A → Q ∈ layer H k T F J D →
        ∀ L ∈ centres H, (z : ℚ) ≤ (positive ω (P ∩ Q) ∩ L).card + (L ∩ F).card + 6*k*δ := by
  obtain ⟨Z,cz,μ,top⟩ := select h hr un pk zt tk
  refine ⟨Z,cz,?_⟩
  intro F hf a b room
  obtain ⟨I,J,cov,zi,zj,ca,cb⟩ := requests (Z:=Z) (a:=a) (b:=b) (un F hf) tk (by omega)
  refine ⟨I,J,cov,zi,zj,fun A ha => ⟨layerResist hr un tk ca ha,layerResist hr un tk cb ha⟩,?_⟩
  intro A D P Q hp hq L hl
  rw [← cz]
  exact centreCross h nn top hf hl cov zi zj hp hq

#print axioms centreCross
#print axioms requests
#print axioms allCentres
end ContactWeights
