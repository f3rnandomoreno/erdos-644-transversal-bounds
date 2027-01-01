import Budget

open Finset Cobertura Seis ContactWeights CoverWeights Presion ManyContacts
namespace Transfer
variable {α β : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {V Z U : Finset α} {k T : ℕ} {ω : α → ℚ} {μ δ : ℚ}
variable {ι : Finset β} {R : β → Lista α}

theorem heaviestQuad (h : Cover H V ω δ) (nn : 0 ≤ δ)
    (top : Top k V Z ω μ) (good : Charged V Z U ω δ)
    (n : ι.card=6) (ok : ∀ i ∈ ι, Corta H (R i)) :
    ∃ j ∈ ι, 3*(Z.card:ℚ) ≤
      4*((common ι (fun i => triples (R i)) U).card + (∑ i ∈ ι, toll U (R i))) +
        3*k*(∑ x ∈ quad (R j), ω x)+21*k*δ ∧
      ((quad (R j)).card:ℚ) ≤
        (common ι (fun i => triples (R i)) U).card + (∑ i ∈ ι, toll U (R i)) := by
  obtain ⟨j,hj,maxj⟩ := exists_max_image ι (fun i => ∑ x ∈ quad (R i), ω x)
    (card_pos.mp (by omega))
  let C := common ι (fun i => triples (R i)) U
  let L : ℚ := C.card + ∑ i ∈ ι, toll U (R i)
  let a := ∑ x ∈ quad (R j), ω x
  have qa := quadInside h (ok j hj)
  have non : 0 ≤ a := sum_nonneg fun x hx => h.nonneg x (qa hx)
  have low : ((quad (R j)).card:ℚ) ≤ L := by
    have p : toll U (R j) ≤ ∑ i ∈ ι, toll U (R i) :=
      single_le_sum (f:=fun i => toll U (R i)) (fun i _ => by unfold toll; positivity) hj
    unfold L
    unfold toll at *
    linarith only [p,Nat.cast_nonneg (α:=ℚ) C.card,
      Nat.cast_nonneg (α:=ℚ) (U ∩ quad (R j)).card]
  have loss (i : β) (hi : i ∈ ι) :
      (∑ x ∈ U \ triples (R i), ω x) ≤ a + μ*toll U (R i) + 3*δ := by
    have mx : (∑ x ∈ quad (R i), ω x) ≤ a := maxj i hi
    unfold toll
    linarith only [mx,precise h top (ok i hi) good.1,
      mul_nonneg top.pos.le (Nat.cast_nonneg (α:=ℚ) (quad (R i)).card)]
  have l := sum_le_sum loss
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,n,nsmul_eq_mul,nsmul_eq_mul] at l
  push_cast at l
  have dmg := damaged ι (fun i => triples (R i)) (U:=U) (ω:=ω)
    (fun x hx => h.nonneg x (mem_sdiff.mp (good.1 hx)).1)
  have cost := mass_le (A:=C) (ω:=ω) (μ:=μ) (fun x hx => top.low _ (good.1 (commonSub hx)))
  have price : 3*(∑ x ∈ Z, ω x) ≤ μ*L+6*a+21*δ := by
    unfold L
    unfold C at cost ⊢
    linarith only [good.2,l,dmg,cost]
  have high : a ≤ (∑ x ∈ Z, ω x) - μ*Z.card + μ*(quad (R j)).card :=
    upperTop top qa
  have claim : 3*(Z.card:ℚ) ≤ 4*L+k*(3*a+21*δ) := by
    apply ManyContacts.clear top (by linarith only [nn,non] : 0 ≤ 3*a+21*δ)
    linarith only [price,high,mul_le_mul_of_nonneg_left low top.pos.le]
  refine ⟨j,hj,?_,low⟩
  change 3*(Z.card:ℚ) ≤ 4*L+3*k*a+21*k*δ
  linarith only [claim]

#print axioms heaviestQuad
end Transfer
