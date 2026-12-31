import VariableRank
import DualColumns

/-!
The first implication of the column lemma, in point counts.
Use the three-product allocation from Live points for the smaller column.
Only the second column needs a separate allocation.
-/

namespace FractionalDual.ColumnCore
open Finset Cobertura Contact FractionalDual.Query
variable {α : Type*} [DecidableEq α] {m T : ℕ} {H : Set (Finset α)}
variable {A B C D E F G P Q R J U L V X Y Z : Finset α}

private theorem separate (jp : J ⊆ P) (jq : J ⊆ Q)
    (all : D ⊆ X ∪ Y ∪ Z ∪ F)
    (sum : X.card + Y.card + Z.card + F.card + 2 * P.card + Q.card + R.card ≤ 3*T)
    (bound : 2*P.card + X.card ≤ 2*T)
    (joint : Q.card + R.card + Y.card + Z.card ≤ T) :
    Packed T J D P X Q Y R Z := by
  obtain ⟨U,V,split,cu,cv,size⟩ :=
    split_two (X:=X) (a:=T-P.card) (b:=T-P.card) (by omega)
  let W := Q ∪ R ∪ Y ∪ Z
  have wc : W.card ≤ Q.card + R.card + Y.card + Z.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (tresCard ..) _)
  have := card_union_le P U
  have := card_union_le P V
  refine finish (L:=W) (M:=P ∪ U) (N:=P ∪ V) (F:=F)
    (by omega) (by omega) (by omega) (by omega)
    (jq.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    (jp.trans subset_union_left) (jp.trans subset_union_left) ?_ ?_ ?_ ?_
  · intro x hx
    have := all hx
    have : x ∈ X → x ∈ U ∪ V := fun h => split h
    simp only [W,mem_union] at *
    grind
  · intro x hx y hy
    rcases mem_union.mp (split hy) with hu|hv
    · exact .inr (.inl ⟨mem_union_left _ hx,mem_union_right _ hu⟩)
    exact .inr (.inr ⟨mem_union_left _ hx,mem_union_right _ hv⟩)
  all_goals
    intro x hx y hy
    left
    simp only [W,mem_union]
    grind

theorem first (hp : P7 H) (hr : Resiste H (3*m+1))
    (size : ∀ F ∈ H, F.card ≤ 4*m) (ha : A ∈ H) (hc : C ∈ H) (hb : B ∈ H)
    (cost : (A ∩ C).card + hits A C B ≤ 3*m)
    (both : 2*(A ∩ C).card + hits A C B ≤ 5*m)
    (alt : (hits A C B < m ∧ 2*(A ∩ C).card + 2*hits A C B ≤ 5*m) ∨
       (∀ G ∈ H, Disjoint G (region A C B) → hits A C G + hits A C B ≤ 3*m))
    (hg : G ∈ H) (free : Disjoint G (region A C B)) :
    6*m < (B ∩ G).card + 2*(A ∩ C).card := by
  by_contra! no
  have eq : region A C B = (A ∩ C) ∪ (B ∩ C) ∪ (B ∩ A) := by
    ext x
    simp only [region,mem_inter,mem_union]
    tauto
  have dis := free
  rw [eq] at dis
  obtain ⟨F,all,total⟩ := assigned (A:=B) (B:=A) (C:=C) dis
  have jp : B ∩ A ∩ C ⊆ A ∩ C := inter_subset_inter inter_subset_right (Subset.refl C)
  have jq : B ∩ A ∩ C ⊆ B ∩ C := inter_subset_inter inter_subset_left (Subset.refl C)
  have jr : B ∩ A ∩ C ⊆ B ∩ A := inter_subset_left
  have budget : hits A C B = (B ∩ C).card + (B ∩ A).card := by
    rw [hits, inter_comm A B, inter_comm C B, add_comm]
  have sg := size G hg
  apply impossible hp hr hb ha hc hg dis
  rcases alt with ⟨narrow,light⟩|discharged
  · apply pack (F:=F)
    exact ⟨jp,jq,jr,all,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega⟩
  have s := discharged G hg free
  unfold hits at s
  rw [inter_comm A B, inter_comm C B] at s
  apply separate jp jq all (by omega) (by omega) (by omega)

#print axioms first
end FractionalDual.ColumnCore
