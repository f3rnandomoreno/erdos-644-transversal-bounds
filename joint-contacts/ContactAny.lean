import ContactCross
import ContactResidual

/-!
Every prescribed anchor has its own exterior veto. The whole intersection
of four replies is charged at the heaviest exterior scale. Each point in
the exterior veto costs four places and contributes three units of contact.
-/
open Finset Cobertura Seis Amplitud TripleCharge CoverWeights Positive
namespace ContactWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F V Z U P Q I J : Finset α} {k T z d m a b w : ℕ}
variable {ω : α → ℚ} {δ : ℚ}

theorem restrictCover (h : Cover H V ω δ) (zv : Z ⊆ V) :
    Cover (remaining H Z) (V \ Z) ω (δ - ∑ x ∈ Z, ω x) := by
  refine ⟨?_,fun x hx => h.nonneg _ (mem_sdiff.mp hx).1,fun F f => h.covers F f.1,?_⟩
  · intro F f x hx
    exact mem_sdiff.mpr ⟨h.inside F f.1 hx,disjoint_left.mp f.2 hx⟩
  linarith only [h.total,sum_sdiff (f:=ω) zv]

theorem supportSize (h : Cover H V ω 0) (hr : Resiste H (T+1))
    (sub : U ⊆ V) (onU : ∀ i ∈ V \ U, ω i = 0) : 2*T ≤ U.card := by
  have bound : (∑ i ∈ U, ω i) ≤ 2 := by
    have := sum_le_sum_of_subset_of_nonneg (f:=ω) sub (fun i hi _ => h.nonneg _ hi)
    linarith only [this,h.total]
  have pay {I : Finset α} (sz : I.card ≤ T) : 1 ≤ ∑ i ∈ U \ I, ω i := by
    obtain ⟨F,hf,miss⟩ := hr I (by omega)
    have pin : F ∩ U ⊆ U \ I :=
      fun x hx => mem_sdiff.mpr ⟨(mem_inter.mp hx).2,disjoint_left.mp miss (mem_inter.mp hx).1⟩
    have eq : ∑ i ∈ F ∩ U, ω i = ∑ i ∈ F, ω i := by
      refine sum_subset inter_subset_left ?_
      intro i fi none
      exact onU i (mem_sdiff.mpr ⟨h.inside F hf fi,fun u => none (mem_inter.mpr ⟨fi,u⟩)⟩)
    exact (h.covers F hf).trans (eq.symm.trans_le
      (sum_le_sum_of_subset_of_nonneg pin (fun _ hx _ => h.nonneg _ (sub (mem_sdiff.mp hx).1))))
  have tu : T < U.card := by
    by_contra! no
    have := pay no
    simp at this
    linarith only [this]
  obtain ⟨I,iu,ci,hi⟩ := heaviest (A:=U) (B:=T) ω tu.le
  have cap := heaviest_remainder iu hi
  rw [ci] at cap
  have big := mul_le_mul_of_nonneg_left (pay ci.le) (Nat.cast_nonneg (α:=ℚ) U.card)
  have nn : 0 ≤ (U.card : ℚ) - T := sub_nonneg.mpr (Nat.cast_le.mpr tu.le)
  exact_mod_cast (show 2*(T : ℚ) ≤ U.card by
    linarith only [big,cap,mul_le_mul_of_nonneg_left bound nn])

/-- Pick outside A only. No optimality assumption on the anchor. -/
theorem exteriorChoice (h : Cover H V ω 0) (hr : Resiste H (T+1))
    (ha : A ∈ H) (room : A.card+z < 2*T) :
    ∃ Z ⊆ V \ A, Z.card = z ∧ ∃ μ : ℚ, 0 < μ ∧
      (∀ x ∈ Z, μ ≤ ω x) ∧ (∀ x ∈ (V \ A) \ Z, ω x ≤ μ) := by
  have support := supportSize h hr (Subset.refl V) (by simp)
  have av := h.inside _ ha
  have enough : z ≤ (V \ A).card := by rw [card_sdiff_of_subset av];omega
  obtain ⟨Z,za,cz,order⟩ := heaviest ω enough
  let Y := (V \ A) \ Z
  have ne : Y.Nonempty := by
    apply card_pos.mp
    unfold Y
    rw [card_sdiff_of_subset za,card_sdiff_of_subset av]
    omega
  obtain ⟨x,hx,maxw⟩ := exists_max_image Y ω ne
  have positive : 0 < ω x := by
    by_contra! small
    have pin : A ∪ Z ⊆ V := union_subset av (za.trans sdiff_subset)
    have zero (i : α) (hi : i ∈ V \ (A ∪ Z)) : ω i = 0 := by
      obtain ⟨iv,no⟩ := mem_sdiff.mp hi
      obtain ⟨na,nz⟩ := not_or.mp (mt mem_union.mpr no)
      have iy : i ∈ Y := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨iv,na⟩,nz⟩
      exact le_antisymm ((maxw i iy).trans small) (h.nonneg i iv)
    have := supportSize h hr pin zero
    have u := card_union_le A Z
    omega
  exact ⟨Z,za,cz,ω x,positive,order x hx,maxw⟩

theorem allAnchors (h : Cover H V ω 0) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (rk : k=4*d+m) (bud : T=3*d+m)
    (pk : 0 < k) (ha : A ∈ H) (zm : 4*z ≤ m) :
    ∃ Z ⊆ V \ A, Z.card = z ∧
    ∀ a b : ℕ, a+b+4*z=m → ∀ I J : Finset α, I ∪ J = A →
      I.card = 2*(d+z)+b → J.card = 2*(d+z)+a →
      Resiste (contacts (remaining H Z) A I) (a+1) ∧
      Resiste (contacts (remaining H Z) A J) (b+1) ∧
      ∀ P ∈ contacts (remaining H Z) A I, ∀ Q ∈ contacts (remaining H Z) A J,
        3*z ≤ (positive ω (P ∩ Q)).card := by
  have ka := un _ ha
  obtain ⟨Z,za,cz,μ,pos,high,low⟩ := exteriorChoice h hr ha (by omega : A.card+z < 2*T)
  have hz : A ∈ remaining H Z := ⟨ha,sdiff_disjoint.symm.mono_right za⟩
  have zv := za.trans sdiff_subset
  have cover := restrictCover h zv
  have res := leftOver (Z:=Z) hr (by omega)
  have rank : ∀ F ∈ remaining H Z, F.card=k := fun F f => un F f.1
  refine ⟨Z,za,cz,?_⟩
  intro a b sum I J part ci cj
  have ia : I ⊆ A := part ▸ (subset_union_left : I ⊆ I ∪ J)
  have ja : J ⊆ A := part ▸ (subset_union_right : J ⊆ I ∪ J)
  refine ⟨contactsResist res rank (by omega) (by omega) hz ia,
    contactsResist res rank (by omega) (by omega) hz ja,?_⟩
  intro P hp Q hq
  have cost := commonWeight (Z:=∅) cover hz part.ge (empty_subset _) (empty_subset _)
    (empty_subset _) hp hq
  rw [sum_empty] at cost
  have pin : positive ω (P ∩ Q) ⊆ (V \ A) \ Z := by
    obtain ⟨B,C,hbc,rfl⟩ := hp
    intro x hx
    have bc := (mem_inter.mp (mem_filter.mp hx).1).1
    have xb := (mem_inter.mp bc).1
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨h.inside B hbc.1.1 xb,disjoint_left.mp hbc.2.2.2.2 bc⟩,disjoint_left.mp hbc.1.2 xb⟩
  have cap := mass_le (A:=positive ω (P ∩ Q)) (ω:=ω) (μ:=μ) (fun x hx => low x (pin hx))
  have floor := sum_le_sum (f:=fun _ => μ) high
  rw [sum_const,nsmul_eq_mul,cz] at floor
  exact_mod_cast (show 3*(z : ℚ) ≤ (positive ω (P ∩ Q)).card by
    apply le_of_mul_le_mul_right _ pos
    linarith only [cap,cost,floor])

#print axioms supportSize
#print axioms exteriorChoice
#print axioms allAnchors
end ContactWeights
