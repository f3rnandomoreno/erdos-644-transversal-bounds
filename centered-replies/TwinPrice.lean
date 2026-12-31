import ShiftedPrice

/-!
Switch the anchor only below a biased threshold. For the upper tail
a pair of minimum intersection supplies the missing overlap bound.
Research directed by Fernando Moreno Ruiz.
-/
namespace TwinPrice
open Finset Cobertura Seis Amplitud
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C P G : Finset α} {k T : ℕ} {R : Lista α}

private theorem min_pair (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) :
    ∃ A ∈ H, ∃ B ∈ H, (A ∩ B).card+T ≤ k ∧
      ∀ C ∈ H, ∀ G ∈ H, (A ∩ B).card ≤ (C ∩ G).card := by
  classical
  obtain ⟨U,hu,_⟩ := hr ∅ (by simp)
  obtain ⟨V,hv,far,_⟩ := prioridad (M:=U) (N:=U) hr (Subset.refl _)
  rw [un _ hu] at far
  have ex : ∃ n : ℕ, ∃ A ∈ H, ∃ B ∈ H, (A ∩ B).card=n :=
    ⟨_,U,hu,V,hv,rfl⟩
  obtain ⟨A,ha,B,hb,ab⟩ := Nat.find_spec ex
  have l := Nat.find_min' ex ⟨U,hu,V,hv,rfl⟩
  refine ⟨A,ha,B,hb,by omega,?_⟩
  intro C hc G hg
  rw [ab]
  exact Nat.find_min' ex ⟨C,hc,G,hg,rfl⟩

private theorem overlap (ep : P=TripleCharge.doubles A B C) (G : Finset α) :
    (C ∩ G).card ≤ (P ∩ G).card + (G \ (A ∪ B)).card := by
  have cov : C ∩ G ⊆ (P ∩ G) ∪ (G \ (A ∪ B)) := by
    intro x h
    obtain ⟨xc,xg⟩ := mem_inter.mp h
    by_cases v : x ∈ A ∪ B
    · have xp : x ∈ P := by
        rw [ep]
        exact mem_union_right _ (mem_inter.mpr ⟨v,xc⟩)
      exact mem_union_left _ (mem_inter.mpr ⟨xp,xg⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨xg,v⟩)
  exact (card_le_card cov).trans (card_union_le _ _)

set_option maxHeartbeats 1300000 in
theorem alternative (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (upper : 6*T ≤ 5*k+1)
    (mn : Minima H R) (pos : 0 < (quad R).card)
    (ha : A ∈ H) (hb : B ∈ H) (far : (A ∩ B).card+T ≤ k)
    (minp : ∀ C ∈ H, ∀ G ∈ H, (A ∩ B).card ≤ (C ∩ G).card) :
    7*T+(quad R).card ≤ 6*k+1 ∨
    82*T+14*(quad R).card ≤ 71*k+11 := by
  by_cases near : 5*T ≤ 4*k+2
  · exact Or.inl (SharpSlope.seven hp hr un rank tk near mn pos)
  obtain ⟨C,hc,pay⟩ := SharpPair.wide hp hr un rank tk ha hb far
  let K := A ∩ B ∩ C
  let P := TripleCharge.doubles A B C
  have count : P.card+(A ∪ B ∪ C).card+K.card=3*k :=
    TripleCharge.mass (un _ ha) (un _ hb) (un _ hc) rfl
  have kd : K.card ≤ (A ∩ B).card := card_le_card inter_subset_left
  have ab := card_union_add_card_inter A B
  rw [un _ ha,un _ hb] at ab
  have width := card_sdiff_add_card C (A ∪ B)
  rw [union_comm C] at width
  have lower : 6*T ≤ k+2*(A ∪ B ∪ C).card+1 := by omega
  by_cases clos : 7*T+(quad R).card ≤ 6*k+1
  · exact Or.inl clos
  by_cases large : k+K.card ≤ (quad R).card+T
  · have := SharpSlope.triple hp hr un rank tk mn pos (A:=A) (B:=B) (C:=C)
      large ha hb hc (by change K.card+T ≤ k; omega)
    omega
  by_cases low : (quad R).card ≤ K.card
  · omega
  have bound := Seis.cota hr un tk mn
  have inc : quad R ⊆ pago R := fun _ h => paga.mpr (.inl (es_quad.mp h))
  have qt : (quad R).card ≤ T := by have := card_le_card inc; omega
  have ip : A ∩ B ⊆ P := subset_union_left
  obtain ⟨G,hg,pg,ig⟩ := prioridad hr ip
  have zero : (A ∩ B ∩ G).card = 0 := by omega
  have away : Disjoint K G := by
    have le : (K ∩ G).card ≤ (A ∩ B ∩ G).card :=
      card_le_card (inter_subset_inter (show K ⊆ A ∩ B from inter_subset_left) (Subset.refl G))
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have meet := minp C hc G hg
  have ol := overlap (A:=A) (B:=B) (C:=C) (P:=P) rfl G
  have width' := card_sdiff_add_card G (A ∪ B)
  rw [union_comm G] at width'
  have bound' : 8*T+2*(quad R).card ≤ 7*k+1+2*(P ∩ G).card := by
    have charge := SharpSlope.triple hp hr un rank tk mn pos (A:=A) (B:=B) (C:=G)
      (by omega) ha hb hg (by omega)
    clear * - ab width' ol meet upper charge
    omega
  by_cases small : P.card < T
  · omega
  let s := P.card-T
  have full : P.card=T+s := by unfold s; omega
  let e := k+s+K.card-(T+(quad R).card)
  have bs : k+s+K.card=T+(quad R).card+e := by unfold e; omega
  by_cases big : k ≤ T+e
  · omega
  have price := ShiftedPrice.main hp hr un (by omega) tk mn qt
    (e:=e) (by omega) ha hb hc (K:=K) rfl (by omega) (P:=P) rfl full bs (by omega)
    hg away (by omega)
  have disc : (A ∪ B ∪ C).card+e+2*T+(quad R).card=4*k := by
    clear * - count full bs
    omega
  have ig' : K.card+(P ∩ G).card+(A ∪ B ∪ C).card+T ≤ 3*k := by
    clear * - count full pg
    omega
  clear * - disc ig' price lower bound'
  omega

theorem main (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (upper : 6*T ≤ 5*k+1)
    (mn : Minima H R) (pos : 0 < (quad R).card) :
    7*T+(quad R).card ≤ 6*k+1 ∨ 82*T+14*(quad R).card ≤ 71*k+11 := by
  obtain ⟨A,ha,B,hb,far,minp⟩ := min_pair hr un tk
  exact alternative hp hr un rank tk upper mn pos ha hb far minp

theorem seven (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (cap : 6*T ≤ 5*k+1) (upper : 16*T ≤ 13*k+16)
    (mn : Minima H R) (pos : 0 < (quad R).card) :
    7*T+(quad R).card ≤ 6*k+1 := by
  have := main hp hr un rank tk cap mn pos
  omega

#print axioms alternative
#print axioms main
#print axioms seven
end TwinPrice
