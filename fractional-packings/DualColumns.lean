import DualLow
import DualHigh

namespace FractionalDual.Query
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {A B C D : Finset α}
variable {H : Set (Finset α)} {m : ℕ}

def hits (A C B : Finset α) := (A ∩ B).card + (C ∩ B).card
def region (A C B : Finset α) := (A ∩ C) ∪ ((A ∪ C) ∩ B)

/-- Weaker output than the published column lemma. The nonnegative
twice-triple-contact correction is discarded. -/
structure Consequences (H : Set (Finset α)) (m : ℕ) (A C B : Finset α) : Prop where
  third : 7*m < 4*(A ∩ C).card + hits A C B
  first : ∀ G ∈ H, Disjoint G (region A C B) →
    6*m < (B ∩ G).card + 2*(A ∩ C).card
  second : ∀ G ∈ H, Disjoint G (A ∩ C) →
    6*m < (outer A C B G).card + 2*(A ∩ C).card + hits A C B

/-- Sufficient hypotheses for the published column lemma. In the last
alternative we use a stronger budget than in that lemma. -/
def ColumnInput (H : Set (Finset α)) (m : ℕ) : Prop :=
  ∀ A ∈ H, ∀ C ∈ H, ∀ B ∈ H,
  5*m ≤ 3*(A ∩ C).card → (A ∩ C).card < 3*m →
  (A ∩ C).card+hits A C B ≤ 3*m → 2*(A ∩ C).card+hits A C B ≤ 5*m →
  ((hits A C B < m ∧ 2*(A ∩ C).card+2*hits A C B ≤ 5*m) ∨
    (∀ G ∈ H, Disjoint G (region A C B) → hits A C G + hits A C B ≤ 3*m)) →
  Consequences H m A C B

private theorem space {G : Finset α} (size : G.card ≤ 4*m) (g : Disjoint G (A ∩ C)) :
    hits A C G + (outer A C B G).card ≤ 4*m := by
  have sep : Disjoint (A ∩ G) (C ∩ G) := by
    rw [disjoint_left]
    intro i hi hj
    exact disjoint_left.mp g (mem_inter.mp hi).2
      (mem_inter.mpr ⟨(mem_inter.mp hi).1,(mem_inter.mp hj).1⟩)
  have cut : Disjoint ((A ∩ G) ∪ (C ∩ G)) (outer A C B G) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [outer,mem_inter,mem_union,mem_sdiff] at hi hj
    grind
  have sub : ((A ∩ G) ∪ (C ∩ G)) ∪ outer A C B G ⊆ G := by
    intro i hi
    simp only [outer,mem_inter,mem_union,mem_sdiff] at hi
    grind
  have b := (card_le_card sub).trans size
  rw [card_union_of_disjoint cut,card_union_of_disjoint sep] at b
  exact b

private theorem ordered (hm : 0 < m) (size : ∀ F ∈ H, F.card ≤ 4*m) (col : ColumnInput H m)
    (ha : A ∈ H) (hc : C ∈ H) (hb : B ∈ H) (hd : D ∈ H)
    (sx : 5*m ≤ 3*(A ∩ C).card)
    (risk : 372*(A ∩ C).card+93*(hits A C B+hits A C D) ≤ 750*m)
    (ord : hits A C B ≤ hits A C D) :
    Consequences H m A C B ∧ Consequences H m A C D := by
  have b := Nat.zero_le (hits A C B)
  have d := Nat.zero_le (hits A C D)
  have x : (A ∩ C).card < 3*m := by omega
  have first := col A ha C hc B hb sx x (by omega) (by omega) (Or.inl ⟨by omega,by omega⟩)
  have third := first.third
  refine ⟨first, col A ha C hc D hd sx x (by omega) (by omega) (Or.inr ?_)⟩
  intro G hg free
  have ex := (disjoint_union_right.mp free).1
  have s := space (B:=B) (size G hg) ex
  have p := first.second G hg ex
  omega

/-- The same column budget applies to both linear tests. -/
theorem columns (hm : 0 < m) (size : ∀ F ∈ H, F.card ≤ 4*m) (col : ColumnInput H m)
    (ha : A ∈ H) (hc : C ∈ H) (hb : B ∈ H) (hd : D ∈ H)
    (sx : 5*m ≤ 3*(A ∩ C).card) (xy : (A ∩ C).card ≤ (B ∩ D).card)
    (budget : 248*(A ∩ C).card+124*(B ∩ D).card+93*charge A C B D ≤ 750*m) :
    Consequences H m A C B ∧ Consequences H m A C D := by
  have sum : hits A C B + hits A C D = charge A C B D := by unfold hits charge; omega
  rcases le_total (hits A C B) (hits A C D) with h | h
  · exact ordered hm size col ha hc hb hd sx (by omega) h
  exact (ordered hm size col ha hc hd hb sx (by omega) h).symm

/-- Dispatch to the product branch or the two-response branch. -/
theorem narrow (hp : P7 H) (hr : Resiste H (3*m+1)) (hm : 0 < m)
    (size : ∀ F ∈ H, F.card ≤ 4*m) (col : ColumnInput H m) (prod : ProductInput H m)
    (ha : A ∈ H) (hc : C ∈ H) (hb : B ∈ H) (hd : D ∈ H)
    (sx : 5*m ≤ 3*(A ∩ C).card) (xy : (A ∩ C).card ≤ (B ∩ D).card)
    (budget : 248*(A ∩ C).card+124*(B ∩ D).card+93*charge A C B D ≤ 750*m)
    (risk : 4*m < (A ∩ C).card+(B ∩ D).card →
      High m (A ∩ C).card (B ∩ D).card (charge A C B D)) : False := by
  have sum : hits A C B + hits A C D = charge A C B D := by unfold hits charge; omega
  have cols := columns hm size col ha hc hb hd sx xy budget
  rcases le_or_gt ((A ∩ C).card+(B ∩ D).card) (4*m) with lo | hi
  · apply low hr size prod ha hc hb hd sx xy budget lo
    intro E he ex
    have a := cols.1.second E he ex
    have b := cols.2.second E he ex
    omega
  apply high hp hr size ha hc hb hd (risk hi)
  intro E he ex em
  have b : (A ∪ C) ∩ B ⊆ cross A C B D := inter_subset_inter (Subset.refl _) subset_union_left
  have d : (A ∪ C) ∩ D ⊆ cross A C B D := inter_subset_inter (Subset.refl _) subset_union_right
  exact ⟨cols.1.first E he (disjoint_union_right.mpr ⟨ex,em.mono_right b⟩),
    cols.2.first E he (disjoint_union_right.mpr ⟨ex,em.mono_right d⟩)⟩

#print axioms columns
#print axioms narrow
end FractionalDual.Query
