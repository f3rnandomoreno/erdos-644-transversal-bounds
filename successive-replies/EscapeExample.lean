import EscapeFan

/-!
Sharp transversal number, exterior pressure, and failure of the
second cost for every family with the stated core and extension data.
Research directed by Fernando Moreno Ruiz.
-/
namespace Escape.Palette
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ} (P : Palette α m)
variable {Y Z A B : Finset α} {a b c : ℕ}

theorem resistant : Resiste P.H (92*m+1) := by
  intro Z z
  by_cases space : 108*m+1 ≤ (P.U \ Z).card
  · obtain ⟨L,E,cl,_,all⟩ := P.fan space
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<L.card by omega)
    exact ⟨E i,(all i hi).1,(all i hi).2.1⟩
  have h := card_sdiff_add_card_inter P.U Z
  have g := card_sdiff_add_card_inter Z P.U
  rw [inter_comm Z P.U] at g
  have sz := P.size
  have zu : Z ⊆ P.U := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  obtain ⟨S,ok,sub⟩ : ∃ S, Valid m P.U P.A S ∧ S ⊆ P.U \ Z := by
    by_cases h : ∃ i, P.A i ⊆ P.U \ Z
    · obtain ⟨i,hi⟩ := h
      exact ⟨P.A i,.inr ⟨i,rfl⟩,hi⟩
    exact ⟨P.U \ Z,.inl ⟨sdiff_subset,by omega,not_exists.mp h⟩,Subset.refl _⟩
  exact ⟨_,⟨S,ok,rfl⟩,disjoint_union_left.mpr
    ⟨sdiff_disjoint.mono_left sub,(P.dis S ok).mono_right zu⟩⟩

theorem upper : ∃ Z : Finset α, Z.card=92*m+1 ∧ ∀ F ∈ P.H, ¬Disjoint F Z := by
  have := P.pos
  have sz := P.size
  obtain ⟨R,ru,cr,miss⟩ := P.centre (V:=P.U) (by omega)
  refine ⟨P.U \ R,by rw [card_sdiff_of_subset ru]; omega,?_⟩
  rintro _ ⟨S,h,rfl⟩ d
  have sr : S ⊆ R := by
    intro x hx
    by_contra n
    exact disjoint_left.mp d (mem_union_left _ hx)
      (mem_sdiff.mpr ⟨(P.basic h).1 hx,n⟩)
  rcases h with h|⟨i,rfl⟩
  · have := card_le_card sr
    have := h.2.1
    omega
  have := miss i
  rw [sdiff_eq_empty_iff_subset.mpr sr,card_empty] at this
  omega

theorem fresh (cost : Z.card+a ≤ 92*m+1) (pa : 2 ≤ a) (ny : Y.card < a*b) :
    ∃ F ∈ P.H, Disjoint F Z ∧ 12*m+1 ≤ (F \ Y).card+b := by
  have sz := P.size
  have zi := card_sdiff_add_card_inter P.U Z
  have ub : (P.U ∩ Z).card ≤ Z.card := card_le_card inter_subset_right
  obtain ⟨L,E,cl,di,all⟩ := P.fan (Z:=Z) (by omega)
  have many : a ≤ L.card := by omega
  have ex : ∃ i ∈ L, ((E i \ P.U) ∩ Y).card < b := by
    by_contra! no
    have := (Nat.mul_le_mul_right b many).trans ((lowerSum no).trans (mass di Y))
    omega
  obtain ⟨i,hi,small⟩ := ex
  obtain ⟨e,d,ce⟩ := all i hi
  have val := card_sdiff_add_card_inter (E i \ P.U) Y
  have h : ((E i \ P.U) \ Y).card ≤ (E i \ Y).card :=
    card_le_card (sdiff_subset_sdiff sdiff_subset (Subset.refl _))
  exact ⟨E i,e,d,by omega⟩

theorem large (cost : Z.card ≤ 28*m) (ny : Y.card ≤ 250*m) :
    ∃ F ∈ P.H, Disjoint F Z ∧ 12*m ≤ (F \ Y).card+3 := by
  have := P.pos
  obtain ⟨F,f,d,h⟩ := P.fresh (Z:=Z) (Y:=Y) (a:=64*m+1) (b:=4)
    (by omega) (by omega) (by omega)
  exact ⟨F,f,d,by omega⟩

theorem thick (ny : Y.card ≤ 220*m) :
    Resiste {F | F ∈ P.H ∧ 5*m < (F \ Y).card} (92*m-32+1) := by
  intro Z z
  have := P.pos
  obtain ⟨F,f,d,h⟩ := P.fresh (Z:=Z) (Y:=Y) (a:=33) (b:=7*m)
    (by omega) (by omega) (by omega)
  exact ⟨F,⟨f,by omega⟩,d⟩

theorem pressure (cost : Z.card ≤ 28*m) (ny : Y.card ≤ 212*m+c) :
    ∃ F ∈ P.H, Disjoint F Z ∧
      (∀ D ∈ P.H, 8*(92*m)+(if 0 < (F \ Y).card then 2 else 0) ≤
        6*(120*m)+3*c+3*(Z \ Y).card+min (D \ (Y \ Z)).card (F \ Y).card+8*(F \ Y).card) ∧
      8*m+1 ≤ c+(Z \ Y).card+4*(F \ Y).card := by
  have pos := P.pos
  by_cases n : Y.card ≤ 250*m
  · obtain ⟨F,f,d,l⟩ := P.large cost n
    refine ⟨F,f,d,fun D _ => ?_,by omega⟩
    split <;> omega
  obtain ⟨F,f,d⟩ := P.resistant Z (by omega)
  refine ⟨F,f,d,fun D _ => ?_,by omega⟩
  split <;> omega

theorem quartet (a : A∈P.H) (b : B∈P.H) (far : (A ∩ B).card ≤ 28*m) :
    ∃ C ∈ P.H, ∃ D ∈ P.H, A ∩ B ∩ D=∅ ∧
      6*(92*m) ≤ 120*m+2*(A ∪ B ∪ C).card ∧
      29*(92*m)+2 ≤ 6*(120*m)+9*(A ∪ B ∪ D ∪ C).card ∧
      212*m+12*m ≤ (A ∪ B ∪ C).card+3 := by
  have pos := P.pos
  have len := card_union_add_card_inter A B
  rw [P.uniform _ a,P.uniform _ b] at len
  obtain ⟨C,c,_,fresh⟩ := P.large (Z:=∅) (Y:=A ∪ B) (by simp) (by omega)
  obtain ⟨D,d,di⟩ := P.resistant (A ∩ B) (by omega)
  have uc := card_union_add_card_inter (A ∪ B) C
  have cv := card_sdiff_add_card_inter C (A ∪ B)
  rw [inter_comm C (A ∪ B)] at cv
  have more : (A ∪ B ∪ C).card ≤ (A ∪ B ∪ D ∪ C).card :=
    card_le_card (union_subset_union subset_union_left (Subset.refl _))
  exact ⟨C,c,D,d,disjoint_iff_inter_eq_empty.mp di.symm,by omega,by omega,by omega⟩

theorem separation :
    ∃ F ∈ P.H, ∃ Y : Finset α, F ⊆ Y ∧ Y.card=212*m ∧
      Resiste {G | G ∈ P.H ∧ 5*m < (G \ Y).card} (92*m-32+1) ∧
      ¬Game P.H (Common Y) 0 2 0 ∧ ¬P7 P.H := by
  have pos := P.pos
  have size := P.size
  obtain ⟨L,E,cl,_,all⟩ := P.fan (Z:=∅) (by simp; omega)
  rw [card_empty] at cl
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<L.card by omega)
  obtain ⟨e,_,w⟩ := all i hi
  let Y := P.U ∪ E i
  have ny : Y.card=212*m := by
    have val := card_union_add_card_inter P.U (E i)
    have c := card_sdiff_add_card_inter (E i) P.U
    rw [inter_comm (E i) P.U] at c
    unfold Y
    omega
  have sparse := P.cheap (Y:=Y) subset_union_left
  refine ⟨E i,e,Y,subset_union_right,ny,P.thick (by omega),
    noGame (by simp : (∅ : Finset α).card ≤ 0) sparse,?_⟩
  intro hp
  have cp := localBound (c:=0) hp P.resistant (by omega : 92*m ≤ 120*m)
    e (P.uniform _ e) (Y:=Y) subset_union_right (by omega) sparse
  have rd : rounding (120*m)=0 := by unfold rounding; split_ifs <;> omega
  rw [rd,card_empty] at cp
  omega

#print axioms resistant
#print axioms upper
#print axioms pressure
#print axioms quartet
#print axioms separation
end Escape.Palette
