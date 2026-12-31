import SharpCore

/-!
Cost of an anchored support with arbitrary slack and a bound on the exterior.
All parameters are integers. Research directed by Fernando Moreno Ruiz.
-/
namespace AnchorCost
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A Y : Finset α} {k T t w : ℕ}

theorem bound (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (_rank : 3*k ≤ 4*T) (tk : T ≤ k) (ha : A∈H) (ay : A ⊆ Y)
    (cy : Y.card=k+T+t) (esc : ∀ F ∈ H, (F \ Y).card ≤ w) :
    8*T ≤ 6*k+4*t+5*w+2 := by
  by_contra! no
  let b := (2*k+w+1)/4
  let e := w/2+1
  have fit : b≤T ∧ k+w≤2*b+e ∧ 2*b≤k+e ∧ 0<e ∧ 3*k+2*t+2*w+1+e ≤ 4*T := by
    unfold b e
    omega
  obtain ⟨le,low,high,pos,gap⟩ := fit
  clear_value b e
  have ka := un _ ha
  have rest := card_sdiff_add_card_eq_card ay
  obtain ⟨X,xa,cx⟩ := exists_subset_card_eq (s:=A) (n:=b) (by omega)
  obtain ⟨Z,zy,cz⟩ := exists_subset_card_eq (s:=Y \ A) (n:=T-b) (by omega)
  obtain ⟨F,f,di⟩ := hr (X ∪ Z) (by have := card_union_le X Z; omega)
  obtain ⟨dx,dz⟩ := disjoint_union_right.mp di
  have xu : X ⊆ A \ F := fun _ h => mem_sdiff.mpr ⟨xa h,disjoint_right.mp dx h⟩
  have sum : (A \ F) ∪ Z ⊆ Y \ F := by
    intro x h
    rcases mem_union.mp h with u|v
    · exact mem_sdiff.mpr ⟨ay (mem_sdiff.mp u).1,(mem_sdiff.mp u).2⟩
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (zy v)).1,disjoint_right.mp dz v⟩
  have extra := card_le_card sum
  have sep : Disjoint (A \ F) Z := (sdiff_disjoint.mono_left zy).symm.mono_left sdiff_subset
  rw [card_union_of_disjoint sep] at extra
  have left := card_sdiff_add_card_inter Y F
  have right := card_sdiff_add_card_inter F Y
  rw [inter_comm,un _ f] at right
  have small := esc F f
  have lo := card_le_card xu
  exact SharpCore.exclude hp hr un tk ha ay cy esc f gap (by omega) (by omega) (by omega)

#print axioms bound
end AnchorCost
