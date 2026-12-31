import ShiftedChoice

/-!
The initial anchor controls a reply with a large exterior to P.
For a smaller exterior we rechoose the anchor, exposing a prescribed
number of points in P. Only half the excess over twice the overlap is
paid in the tolerance. Research directed by Fernando Moreno Ruiz.
-/
namespace ShiftedPrice
open Finset Cobertura Seis Amplitud
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C P F G K : Finset α} {k T e s a c u : ℕ} {R : Lista α}

private theorem balance (P G F : Finset α) :
    (F \ P).card + (F ∩ (P ∩ G)).card =
    (F ∩ G).card + (F \ (P ∪ G)).card := by
  have int : (F ∩ G) \ P = (F \ P) ∩ G := by
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  have rem : (F \ P) \ G = F \ (P ∪ G) := by
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  have first := card_sdiff_add_card_inter (F ∩ G) P
  have second := card_sdiff_add_card_inter (F \ P) G
  rw [int,inter_assoc,inter_comm G P] at first
  rw [rem] at second
  omega

set_option maxHeartbeats 850000 in
theorem main (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 4*k ≤ 5*T) (tk : T ≤ k) (mn : Minima H R) (qt : (quad R).card ≤ T)
    (small : T+e<k) (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H)
    (ek : K = A ∩ B ∩ C) (kd : K.card+T ≤ k)
    (ep : P = TripleCharge.doubles A B C) (full : P.card=T+s)
    (bs : k+s+K.card=T+(quad R).card+e) (near : s ≤ e)
    (hg : G∈H) (away : Disjoint K G) (pg : (P ∩ G).card ≤ s) :
    4*T ≤ 3*k+2*e+1 ∨
    9*T+(quad R).card+(P ∩ G).card ≤ 7*k+4*e+K.card+2 := by
  have kp : K ⊆ P := by
    rw [ek,ep]
    exact inter_subset_left.trans subset_union_left
  have sup (B' : Finset α) (h : B'∈H) (d : Disjoint K B') (u : (P ∩ B').card ≤ s) :=
    GeneralCenter.support hr un mn qt ha hb hc ek d ep full bs small h u
  obtain ⟨a,c,ac,gc,cy,esc⟩ := sup G hg away pg
  let η := (a-2*(P ∩ G).card)/2+1
  let u := (k-η+1)/2
  have facts : 0<η ∧ k ≤ 2*u+η ∧ 2*u ≤ k+1 ∧
      2*u+a ≤ k+η+2*(P ∩ G).card ∧
      k+(P ∩ G).card ≤ T+u ∧ u ≤ k ∧ (P ∩ G).card ≤ u ∧
      k+K.card ≤ T+u ∧ u+K.card ≤ k := by
    unfold u η
    omega
  obtain ⟨pos,low,high,room,cap,uk,take,lk,hk⟩ := facts
  have goal : 4*T ≤ 3*k+2*e+η := by
    by_contra! no
    obtain ⟨F,hf,lo,hi,dis⟩ := ShiftedChoice.split hr un full hg cap uk take
    have kf := un _ hf
    by_cases tiny : (F \ P).card ≤ u
    · obtain ⟨D,hd,d,dc,pay,discount⟩ :=
        ShiftedChoice.expose kp hr lk hk full kf tiny lo
      obtain ⟨a',c',ac',gc',cy',esc'⟩ := sup D hd d dc
      have extra := esc' F hf
      have eq := balance P D F
      have ct := card_sdiff_add_card_inter D F
      rw [inter_comm,un _ hd] at ct
      exact SharpCore.exclude (e:=η) hp hr un tk hd subset_union_right cy' esc' hf
        (by omega) (by omega) (by omega) (by omega)
    have extra := esc F hf
    have eq := balance P G F
    rw [disjoint_iff_inter_eq_empty.mp dis,card_empty] at eq
    have ct := card_sdiff_add_card_inter G F
    rw [inter_comm,un _ hg] at ct
    exact SharpCore.exclude (e:=η) hp hr un tk hg subset_union_right cy esc hf
      (by omega) (by omega) (by omega) (by omega)
  unfold η at *
  omega

#print axioms main
end ShiftedPrice
