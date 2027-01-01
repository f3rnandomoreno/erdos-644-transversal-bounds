import Fan
open Finset Cobertura Seis
namespace Transfer
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
variable {A Y F G D P Q R I J L M X B C : Finset α} {k T s t w : ℕ}

theorem leak {S : Lista α} (hp : P7 H) (un : ∀ F ∈ H, F.card=k)
    (ok : Corta H S) (sub : K ⊆ H) (hr : Resiste K (T+1)) (ny : Y.card=k+T)
    (esc : ∀ E ∈ K, (E \ Y).card ≤ w) :
    21*T ≤ 15*k+(quad S).card+72*w+72 := by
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
  have each (i : Idx) : 4*T+k ≤ (Y ∩ S i).card+(3*k+12*w+12) := by
    have := transfer hp (ok.1 i) (un _ (ok.1 i)) sub hr ny esc
    have a := card_sdiff_add_card_inter (S i) Y
    rw [inter_comm,un _ (ok.1 i)] at a
    omega
  have cnt := sum_le_sum (s:=univ) (fun i _ => each i)
  simp only [sum_add_distrib,sum_const,seis,nsmul_eq_mul,Nat.cast_id] at cnt
  have := card_le_card subq
  omega

#print axioms leak
end Transfer
