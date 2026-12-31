import SharpCore
import Mathlib.Data.Nat.Find

/-!
A balanced veto gives a centred reply for one of two prescribed rows.
The final row maximizes the exterior and need not avoid their intersection.
The choice of anchor is due to the Codex agent Simón in round R9.
Research directed by Fernando Moreno Ruiz.
-/
namespace SharpPair
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B Y : Finset α} {k T : ℕ}

/-- The auxiliary reply F avoids both the intersection and a balanced
selection from the two exclusive parts. We retain the anchor with
the larger number of omissions. -/
theorem center (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (ha : A∈H) (hb : B∈H)
    (far : (A ∩ B).card+T ≤ k) :
    ∃ F ∈ H, Disjoint F (A ∩ B) ∧ ∃ D ∈ H, (D=A ∨ D=B) ∧
      k+(F \ (A ∪ B)).card ≤ 2*(D \ F).card ∧
      2*(D \ F).card ≤ k+2*(F \ (A ∪ B)).card+(k-T-(A ∩ B).card)+1 := by
  let I := A ∩ B
  let u := (T-I.card)/2
  let v := T-I.card-u
  have ka := un _ ha
  have kb := un _ hb
  have ia : I ⊆ A := inter_subset_left
  have ib : I ⊆ B := inter_subset_right
  have ca := card_sdiff_add_card_eq_card ia
  have cb := card_sdiff_add_card_eq_card ib
  change I.card+T ≤ k at far
  have balance : I.card+u+v=T ∧ u≤v ∧ v≤u+1 := by unfold v u; omega
  obtain ⟨U,ua,cu⟩ := exists_subset_card_eq (s:=A \ I) (n:=u) (by omega)
  obtain ⟨V,vb,cv⟩ := exists_subset_card_eq (s:=B \ I) (n:=v) (by omega)
  obtain ⟨F,f,dis⟩ := hr (I ∪ U ∪ V) (by have := tresCard I U V; omega)
  obtain ⟨diu,dv⟩ := disjoint_union_right.mp dis
  obtain ⟨di,_⟩ := disjoint_union_right.mp diu
  have first : I ∪ U ⊆ A \ F := by
    intro x h
    exact mem_sdiff.mpr ⟨union_subset ia (ua.trans sdiff_subset) h,disjoint_right.mp diu h⟩
  have second : I ∪ V ⊆ B \ F := by
    intro x h
    exact mem_sdiff.mpr ⟨union_subset ib (vb.trans sdiff_subset) h,
      disjoint_right.mp (disjoint_union_right.mpr ⟨di,dv⟩) h⟩
  have low := card_le_card first
  have low' := card_le_card second
  rw [card_union_of_disjoint (sdiff_disjoint.mono_left ua).symm,cu] at low
  rw [card_union_of_disjoint (sdiff_disjoint.mono_left vb).symm,cv] at low'
  have pair : (A \ F) ∩ (B \ F) = I := by
    ext x
    have miss : x∈I → x∉F := fun h => disjoint_right.mp di h
    simp only [I,mem_inter,mem_sdiff] at miss ⊢
    tauto
  have sum := card_union_add_card_inter (A \ F) (B \ F)
  rw [← union_sdiff_distrib,pair] at sum
  have ab := card_union_add_card_inter A B
  change (A ∪ B).card+I.card = _ at ab
  have left := card_sdiff_add_card_inter (A ∪ B) F
  have right := card_sdiff_add_card_inter F (A ∪ B)
  rw [inter_comm F,un _ f] at right
  refine ⟨F,f,di,?_⟩
  change ∃ D ∈ H, (D=A ∨ D=B) ∧
    k+(F \ (A ∪ B)).card ≤ 2*(D \ F).card ∧
    2*(D \ F).card ≤ k+2*(F \ (A ∪ B)).card+(k-T-I.card)+1
  by_cases order : (A \ F).card ≤ (B \ F).card
  · exact ⟨B,hb,.inr rfl,by omega,by omega⟩
  exact ⟨A,ha,.inl rfl,by omega,by omega⟩

/-- The ambient set and the family may be infinite. Exterior sizes
are bounded natural numbers, so the maximum is attained. -/
private theorem max_exterior (ha : A∈H) (un : ∀ F ∈ H, F.card=k) (Y : Finset α) :
    ∃ C ∈ H, ∀ F ∈ H, (F \ Y).card ≤ (C \ Y).card := by
  classical
  let P := fun n : ℕ => ∃ C ∈ H, (C \ Y).card=n
  have bound (F : Finset α) (f : F ∈ H) : (F \ Y).card ≤ k :=
    (card_le_card sdiff_subset).trans (un F f).le
  obtain ⟨C,c,eq⟩ := Nat.findGreatest_spec (P:=P) (bound A ha) ⟨A,ha,rfl⟩
  refine ⟨C,c,?_⟩
  intro F f
  rw [eq]
  exact Nat.le_findGreatest (P:=P) (bound F f) ⟨F,f,rfl⟩

/-- An unrestricted third row with twice its exterior in the price.
No positivity or minimality assumption on six-row lists is used. -/
theorem wide (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (ha : A∈H) (hb : B∈H)
    (far : (A ∩ B).card+T ≤ k) :
    ∃ C ∈ H, 4*T ≤ 3*k+2*(k-T-(A ∩ B).card)+2*(C \ (A ∪ B)).card+1 := by
  obtain ⟨F,f,_,D,d,side,lo,hi⟩ := center hr un rank tk ha hb far
  obtain ⟨C,c,esc⟩ := max_exterior ha un (A ∪ B)
  have dy : D ⊆ A ∪ B := by
    rcases side with rfl|rfl
    · exact subset_union_left
    exact subset_union_right
  have ab := card_union_add_card_inter A B
  rw [un _ ha,un _ hb] at ab
  have size : (A ∪ B).card=k+T+(k-T-(A ∩ B).card) := by omega
  have small := esc F f
  refine ⟨C,c,?_⟩
  by_contra! no
  exact SharpCore.exclude (e:=1) hp hr un tk d dy size esc f
    (by omega) (by omega) (by omega) (by omega)

#print axioms center
#print axioms wide
end SharpPair
