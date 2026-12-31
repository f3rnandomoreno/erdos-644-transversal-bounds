import FiveCost

/-!
Two independently resistant classes of replies. The vetoes both contain a
prescribed cut and together remove exactly T+b points from a given row.
Fernando Moreno Ruiz, project lead.
-/

namespace SplitVetos
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {D F G Z U V : Finset α} {T b r : ℕ}

def Replies (H : Set (Finset α)) (U : Finset α) :=
  { F | F ∈ H ∧ Disjoint F U }

theorem inherit_resistance (hr : Resiste H (T+1)) (ub : U.card+r ≤ T) :
    Resiste (Replies H U) (r+1) := by
  intro W w
  have union := card_union_le U W
  obtain ⟨F,f,fw⟩ := hr (U ∪ W) (by omega)
  exact ⟨F,⟨f,fw.mono_right subset_union_left⟩,fw.mono_right subset_union_right⟩

theorem split (hr : Resiste H (T+1)) (zd : Z ⊆ D) (zb : Z.card+b ≤ T)
    (dk : T+b ≤ D.card) :
    ∃ U V : Finset α, Z ⊆ U ∧ Z ⊆ V ∧ U ⊆ D ∧ V ⊆ D ∧ (U ∪ V).card = T+b ∧
      Resiste (Replies H U) ((T-Z.card-b)/2+1) ∧
      Resiste (Replies H V) ((T-Z.card-b)/2+1) := by
  obtain ⟨W,zw,wd,cw⟩ := exists_subsuperset_card_eq (n := T+b) zd (by omega) dk
  let R := W \ Z
  obtain ⟨S,sr,cs⟩ := exists_subset_card_eq (s := R) (n := R.card/2) (by omega)
  have rw' : R ⊆ W := sdiff_subset
  have sw : S ⊆ W := sr.trans rw'
  have vw : R \ S ⊆ W := sdiff_subset.trans rw'
  have eq : Z ∪ S ∪ (Z ∪ (R \ S)) = W := by
    ext x
    have z : x ∈ Z → x ∈ W := fun xz => zw xz
    have s : x ∈ S → x ∈ W := fun xs => sw xs
    simp only [R,mem_union,mem_sdiff]
    grind
  have rest : R.card + Z.card = W.card := card_sdiff_add_card_eq_card zw
  have rem := card_sdiff_add_card_eq_card sr
  have u := card_union_le Z S
  have v := card_union_le Z (R \ S)
  refine ⟨Z ∪ S,Z ∪ (R \ S),subset_union_left,subset_union_left,
    (union_subset zw sw).trans wd,(union_subset zw vw).trans wd,by rw [eq,cw],
    inherit_resistance hr ?_,inherit_resistance hr ?_⟩ <;> omega

theorem residual (sub : U ∪ V ⊆ D) (f : Disjoint F U) (g : Disjoint G V) :
    (D ∩ F ∩ G).card + (U ∪ V).card ≤ D.card := by
  have small : D ∩ F ∩ G ⊆ D \ (U ∪ V) := by
    intro x hx
    obtain ⟨xdf,xg⟩ := mem_inter.mp hx
    obtain ⟨xd,xf⟩ := mem_inter.mp xdf
    exact mem_sdiff.mpr ⟨xd,fun h => (mem_union.mp h).elim
      (disjoint_left.mp f xf) (disjoint_left.mp g xg)⟩
  have := card_le_card small
  have := card_sdiff_add_card_eq_card sub
  omega

#print axioms inherit_resistance
#print axioms split
#print axioms residual
end SplitVetos
