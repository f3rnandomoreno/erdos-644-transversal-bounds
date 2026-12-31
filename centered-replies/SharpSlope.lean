import PrescribedStar
import GeneralCenter
import SharpPair
import SharpCore

/-!
Two bounds for a distant pair. The lower bounds for triple unions
are independent of any minimum. The upper bound on the same triple
uses a fifth arbitrary position and allows a common intersection.
Research directed by Fernando Moreno Ruiz.
-/
namespace SharpSlope
open Finset Cobertura Seis Amplitud
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C : Finset α} {k T : ℕ} {R : Lista α}

theorem triple (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (mn : Minima H R) (_pos : 0 < (quad R).card)
    (large : k+(A ∩ B ∩ C).card ≤ (quad R).card + T)
    (ha : A∈H) (hb : B∈H) (hc : C∈H) (kd : (A ∩ B ∩ C).card+T ≤ k) :
    8*T+2*(quad R).card+2*(A ∪ B ∪ C).card ≤ 11*k+1 ∨
    T+(quad R).card+(A ∪ B ∪ C).card ≤ 3*k := by
  have bound := Seis.cota hr un tk mn
  have inc : quad R ⊆ pago R := fun _ h => paga.mpr (.inl (es_quad.mp h))
  have qt : (quad R).card ≤ 3*(k-T) := by have := card_le_card inc; omega
  have width := NucleoMenor.amplitud hr un ha hb hc hc mn (by omega)
    (lt_of_le_of_lt (card_le_card inter_subset_left) (by omega))
  rw [union_assoc (A ∪ B) C C,union_idempotent] at width
  let e := 4*k-((A ∪ B ∪ C).card+2*T+(quad R).card)
  have eq : (A ∪ B ∪ C).card+e+2*T+(quad R).card=4*k := by unfold e; omega
  by_cases small : T+e<k
  · obtain ⟨G,g,Y,gy,a,c,ac,cy,esc,F,f,lo,hi⟩ :=
      GeneralCenter.main hr un rank tk mn qt large small ha hb hc rfl kd eq
    left
    by_contra! no
    exact SharpCore.exclude (e:=1) hp hr un tk g gy cy esc f (by omega) lo hi (by omega)
  right
  omega

theorem pair (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (mn : Minima H R) (pos : 0 < (quad R).card)
    (ha : A∈H) (hb : B∈H) (far : (A ∩ B).card+T ≤ k) :
    38*T+6*(quad R).card+2*(k-T-(A ∩ B).card) ≤ 33*k+7 ∨
    10*T+3*(quad R).card+(k-T-(A ∩ B).card) ≤ 9*k+2 ∨
    (quad R).card+T < k := by
  by_cases large : k ≤ (quad R).card + T
  case neg => exact Or.inr (Or.inr (by omega))
  obtain ⟨C,hc,empty,payment⟩ := PrescribedStar.pair hp hr un tk ha hb far (by omega)
  have h0 : (A ∩ B ∩ C).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp empty.symm,card_empty]
  have pay := triple hp hr un rank tk mn pos (A:=A) (B:=B) (C:=C) (by omega) ha hb hc (by omega)
  have ab := card_union_add_card_inter A B
  have ka := un _ ha
  have kb := un _ hb
  have width := card_sdiff_add_card C (A ∪ B)
  rw [union_comm C] at width
  omega

theorem fixed (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (upper : 6*T ≤ 5*k+1)
    (mn : Minima H R) (pos : 0 < (quad R).card)
    (ha : A∈H) (hb : B∈H) (far : (A ∩ B).card+T ≤ k) :
    38*T+6*(quad R).card+2*(k-T-(A ∩ B).card) ≤ 33*k+7 := by
  have := pair hp hr un rank tk mn pos ha hb far
  omega

theorem main (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (upper : 6*T ≤ 5*k+1)
    (mn : Minima H R) (pos : 0 < (quad R).card) :
    38*T+6*(quad R).card ≤ 33*k+7 := by
  obtain ⟨A,ha,_⟩ := hr ∅ (by simp)
  obtain ⟨B,hb,far,_⟩ := prioridad (M:=A) (N:=A) hr (Subset.refl _)
  rw [un _ ha] at far
  exact (Nat.le_add_right _ _).trans (fixed hp hr un rank tk upper mn pos ha hb (by omega))

/-- A wider triple may have common points. The resulting alternative
bounds the positive minimum against each distant pair separately. -/
theorem arbitrary (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (mn : Minima H R) (pos : 0 < (quad R).card)
    (ha : A∈H) (hb : B∈H) (far : (A ∩ B).card+T ≤ k) :
    7*T+(quad R).card ≤ 6*k+1 ∨ 8*T+2*(quad R).card ≤ 7*k+1 ∨
    (quad R).card+T < k+(A ∩ B).card := by
  by_cases large : k+(A ∩ B).card ≤ (quad R).card+T
  case neg => exact Or.inr (Or.inr (by omega))
  obtain ⟨C,hc,payment⟩ := SharpPair.wide hp hr un rank tk ha hb far
  have ik : (A ∩ B ∩ C).card ≤ (A ∩ B).card := card_le_card inter_subset_left
  have pay := triple hp hr un rank tk mn pos (A:=A) (B:=B) (C:=C) (by omega) ha hb hc (by omega)
  have ab := card_union_add_card_inter A B
  have ka := un _ ha
  have kb := un _ hb
  have width := card_sdiff_add_card C (A ∪ B)
  rw [union_comm C] at width
  omega

theorem seven (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (upper : 5*T ≤ 4*k+2)
    (mn : Minima H R) (pos : 0 < (quad R).card) :
    7*T+(quad R).card ≤ 6*k+1 := by
  obtain ⟨A,ha,_⟩ := hr ∅ (by simp)
  obtain ⟨B,hb,far,_⟩ := prioridad (M:=A) (N:=A) hr (Subset.refl _)
  rw [un _ ha] at far
  have pay := arbitrary hp hr un rank tk mn pos ha hb (by omega)
  omega

#print axioms arbitrary
#print axioms seven
#print axioms triple
#print axioms pair
#print axioms fixed
#print axioms main
end SharpSlope
