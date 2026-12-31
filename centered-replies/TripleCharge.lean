import Pressure

/-!
A fifth-row test confines every row to the union of a prescribed reply
and the points of degree at least two of any triple.
Fernando Moreno Ruiz, project lead.
-/

namespace TripleCharge
open Finset Cobertura Seis Amplitud
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C P F G K : Finset α} {k T e ρ a : ℕ} {R : Lista α}

def doubles (A B C : Finset α) := (A ∩ B) ∪ ((A ∪ B) ∩ C)

theorem mass (ha : A.card=k) (hb : B.card=k) (hc : C.card=k)
    (eq : K = A ∩ B ∩ C) :
    (doubles A B C).card + (A ∪ B ∪ C).card + K.card = 3*k := by
  have sep : (A ∩ B) ∩ ((A ∪ B) ∩ C) = K := by
    ext x
    simp only [eq,mem_inter,mem_union]
    tauto
  have h := card_union_add_card_inter (A ∩ B) ((A ∪ B) ∩ C)
  rw [sep] at h
  have c1 := card_union_add_card_inter A B
  have c2 := card_union_add_card_inter (A ∪ B) C
  unfold doubles
  omega

set_option maxHeartbeats 1300000 in
theorem tight (hr : Resiste H (T+1)) (mn : Minima H R) (qt : (quad R).card ≤ T)
    (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H) (hg : G ∈ H) (hf : F ∈ H)
    (ek : K = A ∩ B ∩ C) (empty : Disjoint K G) (ep : P = doubles A B C)
    (less : ((K ∪ (P ∩ G)) ∩ F).card < (quad R).card) :
    (quad R).card + T ≤ (K ∪ (P ∩ G)).card + ((P ∪ (G ∩ (A ∪ B ∪ C))) ∩ F).card := by
  let J := (K ∪ (P ∩ G)) ∩ F
  let S := (K ∪ (P ∩ G)) ∪ ((P ∪ (G ∩ (A ∪ B ∪ C))) ∩ F)
  have js : J ⊆ S := inter_subset_left.trans subset_union_left
  obtain ⟨W,hw,sw,jw⟩ := prioridad hr js
  have small : J.card < (quad R).card :=
    less
  have dj : Disjoint J W := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have old (x : α) : grado A B C G x ≤ 3 ∧
      (3 ≤ grado A B C G x → x ∈ K ∪ (P ∩ G)) ∧ (2 ≤ grado A B C G x → x ∈ P ∪ (G ∩ (A ∪ B ∪ C))) := by
    have deny := (disjoint_left.mp empty) (a := x)
    simp only [ek,ep,doubles,mem_inter,mem_union,grado,ind] at deny ⊢
    clear * - deny
    split_ifs <;> grind
  have bound (x : α) : (occ (lista A B C G F W) x).card ≤ 4 ∧
      ((occ (lista A B C G F W) x).card = 4 → x ∈ J ∪ (S ∩ W)) := by
    rw [seisFilas]
    obtain ⟨cap,high,mid⟩ := old x
    have deny := (disjoint_left.mp dj) (a := x)
    simp only [J,S,mem_union,mem_inter,ind] at high mid deny ⊢
    clear * - cap high mid deny
    split_ifs <;> grind
  have good : Corta H (lista A B C G F W) := by
    constructor
    · intro i
      unfold lista
      split <;> assumption
    exact fun x => (bound x).1
  have sub : quad (lista A B C G F W) ⊆ J ∪ (S ∩ W) :=
    fun x hx => (bound x).2 (es_quad.mp hx)
  have pay := (mn.2 _ good).trans ((card_le_card sub).trans (card_union_le _ _))
  have both : (K ∪ (P ∩ G)) ∩ ((P ∪ (G ∩ (A ∪ B ∪ C))) ∩ F) = J := by
    ext x
    simp only [J,ek,ep,doubles,mem_union,mem_inter]
    tauto
  have charge := card_union_add_card_inter (K ∪ (P ∩ G)) ((P ∪ (G ∩ (A ∪ B ∪ C))) ∩ F)
  rw [both] at charge
  change S.card + J.card = _ at charge
  omega

theorem test (hr : Resiste H (T+1)) (mn : Minima H R) (qt : (quad R).card ≤ T)
    (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H) (hg : G ∈ H) (hf : F ∈ H)
    (ek : K = A ∩ B ∩ C) (empty : Disjoint K G) (ep : P = doubles A B C)
    (less : K.card + (P ∩ G).card < (quad R).card) :
    (quad R).card + T ≤ K.card + (P ∩ G).card + ((P ∪ G) ∩ F).card := by
  have u := card_union_le K (P ∩ G)
  have below := tight hr mn qt ha hb hc hg hf ek empty ep
    (lt_of_le_of_lt (card_le_card inter_subset_left) (lt_of_le_of_lt u less))
  have incl : (P ∪ (G ∩ (A ∪ B ∪ C))) ∩ F ⊆ (P ∪ G) ∩ F :=
    inter_subset_inter (union_subset_union (Subset.refl _) inter_subset_left) (Subset.refl _)
  exact below.trans (Nat.add_le_add u (card_le_card incl))

#print axioms mass
#print axioms tight
#print axioms test
end TripleCharge
