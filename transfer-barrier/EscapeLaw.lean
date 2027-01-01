import Budget
open Finset Cobertura Seis
namespace Transfer
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
variable {A Y F G D P Q R I J L M X B C : Finset α} {k T s t w : ℕ}

theorem support (hp : P7 H) (ha : A ∈ H) (sub : K ⊆ H) (hr : Resiste K (T+1))
    (outside : ∀ E ∈ K, (E \ Y).card ≤ w) :
    6*T ≤ 2*Y.card+(A ∩ Y).card+12*w+7 := by
  have v := card_sdiff_add_card_inter Y A
  rw [inter_comm Y A] at v
  by_contra! no
  exact fan (s:=((A ∩ Y).card+3)/4) (t:=((Y \ A).card+2)/3) hp ha sub hr outside
    (by omega) (by omega) (by omega)

theorem arbitrary {S : Lista α} (hp : P7 H)
    (ok : Corta H S) (sub : K ⊆ H) (hr : Resiste K (T+1))
    (esc : ∀ E ∈ K, (E \ Y).card ≤ w) :
    36*T ≤ 15*Y.card+(quad S).card+72*w+42 := by
  have inc : (∑ x ∈ Y, (occ S x).card) = ∑ i : Idx, (Y ∩ S i).card := by
    simp only [occ,card_filter]
    rw [sum_comm]
    have eq (i : Idx) : Y.filter (fun x => x ∈ S i) = Y ∩ S i := by ext; simp
    simp_rw [← card_filter,eq]
  have one (x : α) : (occ S x).card ≤ 3 + if x ∈ quad S then 1 else 0 := by
    have := ok.2 x
    simp only [es_quad]
    split <;> omega
  have bound := sum_le_sum (s:=Y) (fun x _ => one x)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← card_filter,inc] at bound
  have subq : Y.filter (fun x => x ∈ quad S) ⊆ quad S := fun _ h => (mem_filter.mp h).2
  have each (i : Idx) : 6*T ≤ (Y ∩ S i).card+(2*Y.card+12*w+7) := by
    have a := support hp (ok.1 i) sub hr esc
    rw [inter_comm] at a
    omega
  have cnt := sum_le_sum (s:=univ) (fun i _ => each i)
  simp only [sum_add_distrib,sum_const,seis,nsmul_eq_mul,Nat.cast_id] at cnt
  have := card_le_card subq
  omega

open CoverWeights
theorem residualCost {S : Lista α} {V : Finset α} {ω : α → ℚ} {u : ℚ}
    (hp : P7 H) (un : ∀ F ∈ H, F.card=k) (ok : Corta H S)
    (sub : K ⊆ H) (hr : Resiste K (T+1)) (tk : T ≤ k) (pt : 0 < T)
    (cover : Fractional K V ω u) :
    72*(T : ℚ)+21*T*u ≤ (87*k+(quad S).card+42)*u := by
  have un' : ∀ F ∈ K, F.card=k := fun F h => un F (sub h)
  obtain ⟨A,L,μ,w,D⟩ := select_frame cover un' hr tk pt
  have c := arbitrary hp ok sub hr D.exterior
  rw [D.core_card] at c
  have cr : 36*(T:ℚ) ≤ 15*((k:ℚ)+T)+(quad S).card+72*w+42 := by exact_mod_cast c
  have prod := D.exterior_product cover un'
  linarith only [prod,mul_le_mul_of_nonneg_right cr (cover.nonneg_u D.anchor)]

#print axioms residualCost
#print axioms support
#print axioms arbitrary
end Transfer
