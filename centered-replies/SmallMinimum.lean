import SharpSlope
import AnchorCost

/-!
A single exposure suffices even when the double points do not fill
the initial veto. The resulting bound complements the sevenfold slope.
Research directed by Fernando Moreno Ruiz.
-/
namespace SmallMinimum
open Finset Cobertura Seis Amplitud
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C P K G : Finset α} {k T : ℕ} {R : Lista α}

theorem padded (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (mn : Minima H R) (qt : (quad R).card ≤ T)
    (ha : A∈H) (hb : B∈H) (hc : C∈H) (far : (A ∩ B).card+T ≤ k)
    (ek : K = A ∩ B ∩ C) (ep : P = TripleCharge.doubles A B C)
    (hg : G∈H) (away : Disjoint K G) (pg : (P ∩ G).card ≤ P.card-T)
    (lt : K.card+(P ∩ G).card < (quad R).card) :
    13*T + 5*(quad R).card ≤ 11*k + 5*K.card + 5*(P.card-T) + 2 := by
  let c := P.card-T-(P ∩ G).card
  let w := k+K.card+(P ∩ G).card-(T+(quad R).card)
  have pay := fun F f => TripleCharge.test hr mn qt ha hb hc hg (F:=F) f ek away ep lt
  have ab := card_union_add_card_inter A B
  rw [un _ ha,un _ hb] at ab
  have lo : (A ∪ B).card ≤ (P ∪ G ∪ (A ∪ B)).card := card_le_card subset_union_right
  have hi : (P ∪ G).card ≤ (P ∪ G ∪ (A ∪ B)).card := card_le_card subset_union_left
  have pgc := card_union_add_card_inter P G
  rw [un _ hg] at pgc
  obtain ⟨Y,py,_,cy⟩ := exists_subsuperset_card_eq
    (show P ∪ G ⊆ P ∪ G ∪ (A ∪ B) from subset_union_left)
    (n:=k+T+c) (by unfold c; omega) (by unfold c; omega)
  have small : T+(quad R).card ≤ k+K.card+(P ∩ G).card := by
    have := pay G hg
    have := card_le_card (show (P ∪ G) ∩ G ⊆ G from inter_subset_right)
    have := un _ hg
    omega
  have esc (F : Finset α) (f : F ∈ H) : (F \ Y).card ≤ w := by
    have := pay F f
    have := card_le_card (inter_subset_inter py (Subset.refl F))
    have cap := card_sdiff_add_card_inter F Y
    rw [inter_comm,un _ f] at cap
    unfold w
    omega
  have := AnchorCost.bound hp hr un rank tk hg (subset_union_right.trans py) cy esc
  unfold c w at *
  omega

theorem triple (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (mn : Minima H R)
    (ha : A∈H) (hb : B∈H) (hc : C∈H) (far : (A ∩ B).card+T ≤ k) :
    18*T+5*(quad R).card+5*(A ∪ B ∪ C).card ≤ 26*k+2 ∨
    13*T+5*(quad R).card ≤ 11*k+5*(A ∩ B ∩ C).card+2 ∨
    T+(quad R).card+(A ∪ B ∪ C).card ≤ 3*k ∨
    (quad R).card ≤ (A ∩ B ∩ C).card := by
  have bound := Seis.cota hr un tk mn
  have inc : quad R ⊆ pago R := fun _ h => paga.mpr (.inl (es_quad.mp h))
  have qt : (quad R).card ≤ T := by have := card_le_card inc; omega
  let K := A ∩ B ∩ C
  let P := TripleCharge.doubles A B C
  have count : P.card+(A ∪ B ∪ C).card+K.card=3*k :=
    TripleCharge.mass (un _ ha) (un _ hb) (un _ hc) rfl
  have kp : K ⊆ P := inter_subset_left.trans subset_union_left
  have kd : K.card ≤ (A ∩ B).card := card_le_card inter_subset_left
  obtain ⟨G,hg,pg,kg⟩ := prioridad hr kp
  have away : Disjoint K G := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  by_cases lt : K.card+(P ∩ G).card < (quad R).card
  · have := padded hp hr un rank tk mn qt ha hb hc far (K:=K) (P:=P) rfl rfl hg away pg lt
    unfold K at *
    omega
  unfold K at *
  omega

theorem fixed (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (mn : Minima H R)
    (ha : A∈H) (hb : B∈H) (far : (A ∩ B).card+T ≤ k) :
    66*T+10*(quad R).card ≤ 57*k+9 ∨
    18*T+5*(quad R).card+5*(k-T-(A ∩ B).card) ≤ 16*k+2 ∨
    8*T+2*(quad R).card ≤ 7*k+1 ∨
    (quad R).card ≤ (A ∩ B).card := by
  obtain ⟨C,hc,payment⟩ := SharpPair.wide hp hr un rank tk ha hb far
  have ik : (A ∩ B ∩ C).card ≤ (A ∩ B).card := card_le_card inter_subset_left
  have pay := triple hp hr un rank tk mn ha hb hc far
  have ab := card_union_add_card_inter A B
  have ka := un _ ha
  have kb := un _ hb
  have width := card_sdiff_add_card C (A ∪ B)
  rw [union_comm C] at width
  omega

theorem main (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (upper : 6*T ≤ 5*k+1)
    (mn : Minima H R) :
    66*T+10*(quad R).card ≤ 57*k+9 := by
  obtain ⟨A,ha,_⟩ := hr ∅ (by simp)
  obtain ⟨B,hb,far,_⟩ := prioridad (M:=A) (N:=A) hr (Subset.refl _)
  rw [un _ ha] at far
  have := fixed hp hr un rank tk mn ha hb (by omega)
  omega

#print axioms padded
#print axioms triple
#print axioms fixed
#print axioms main
end SmallMinimum
