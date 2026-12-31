import ColumnSecond

/-!
The last column bound follows by varying two pieces of the fifth veto.
The four previous rows have no product constraint in reserve.
-/
namespace FractionalDual.ColumnCore
open Finset Cobertura Contact FractionalDual.Query
variable {α : Type*} [DecidableEq α] {m T : ℕ} {H : Set (Finset α)}
variable {A B C D E F G P Q R J U L V X Y Z : Finset α}

set_option maxHeartbeats 1000000 in
private theorem final (hp : P7 H) (hr : Resiste H (T+1))
    (ha : A ∈ H) (hc : C ∈ H) (hb : B ∈ H) (hg : G ∈ H) (hf : F ∈ H)
    (miss : Disjoint G (region A C B))
    (avoid : Disjoint F ((A ∪ C) ∩ B)) (tail : Disjoint F (G \ B))
    (short : (A ∩ C).card + ((B ∩ G) ∩ F).card ≤ T)
    (cost : (A ∩ C).card + ((A ∩ C) ∩ F).card + (B ∩ G).card ≤ 2*T) :
    False := by
  let L := (A ∩ C) ∪ ((B ∩ G) ∩ F)
  let V := (A ∩ C) ∩ F
  have bound : L.card ≤ (A ∩ C).card + ((B ∩ G) ∩ F).card := card_union_le ..
  have sub : V ⊆ A ∩ C := inter_subset_left
  have v := card_le_card sub
  have rem := card_sdiff_add_card_inter (B ∩ G) F
  obtain ⟨U,W,split,c1,c2,_⟩ :=
    split_two (X:=(B ∩ G) \ F) (a:=T-L.card) (b:=T-V.card) (by unfold V at *; omega)
  have := card_union_le L U
  have := card_union_le V W
  apply forbid hp hr ha hb hc hf hg (L:=L ∪ U) (V:=V ∪ W) (by omega) (by omega)
  have facts (z : α) : (z ∈ G → z ∉ region A C B) ∧
      (z ∈ F → z ∉ (A ∪ C) ∩ B) ∧ (z ∈ F → z ∉ G \ B) ∧
      (z ∈ (B ∩ G) \ F → z ∈ U ∪ W) :=
    ⟨fun h => disjoint_left.mp miss h, fun h => disjoint_left.mp avoid h,
      fun h => disjoint_left.mp tail h, fun h => split h⟩
  intro x y a b c f g
  have hx := facts x
  have hy := facts y
  simp only [L,V,region,mem_inter,mem_union,mem_sdiff] at hx hy ⊢
  grind

set_option maxHeartbeats 1300000 in
theorem third (hp : P7 H) (hr : Resiste H (3*m+1))
    (size : ∀ F ∈ H, F.card ≤ 4*m) (ha : A ∈ H) (hc : C ∈ H) (hb : B ∈ H)
    (cost : (A ∩ C).card + hits A C B ≤ 3*m)
    (prior : lower H A C B m) :
    7*m < 4*(A ∩ C).card + hits A C B := by
  by_contra! no
  have side := side_le A C B
  have cap : (region A C B).card ≤ (A ∩ C).card + ((A ∪ C) ∩ B).card := card_union_le ..
  obtain ⟨G,hg,miss,cut⟩ := reply hr (region A C B) (B \ (A ∪ C)) (by omega)
  have pay := prior G hg miss
  have total := card_sdiff_add_card_inter B (A ∪ C)
  rw [inter_comm B (A ∪ C)] at total
  have identity : (B \ (A ∪ C)) ∩ G = B ∩ G := by
    ext x
    have gx : x ∈ G → x ∉ region A C B := fun h => disjoint_left.mp miss h
    simp only [region,mem_inter,mem_union,mem_sdiff] at gx ⊢
    grind
  rw [identity] at cut
  have kb := size B hb
  have kg := size G hg
  have gt := card_sdiff_add_card_inter G B
  rw [inter_comm G B] at gt
  let d := (B ∩ G).card
  let r := 3*m - (A ∩ C).card
  have lo : 2*r < d := by unfold r d; omega
  have hi : d ≤ m + (A ∩ C).card := by unfold d; omega
  obtain ⟨U,ub,uc⟩ :=
    exists_subset_card_eq (s:=B ∩ G) (n:=d-r) (by unfold d; omega)
  obtain ⟨W,wa,wc⟩ :=
    exists_subset_card_eq (s:=A ∩ C) (n:=d-2*r) (by unfold r at *; omega)
  let Z := ((A ∪ C) ∩ B) ∪ (G \ B) ∪ U ∪ W
  have capZ : Z.card ≤ ((A ∪ C) ∩ B).card + (G \ B).card + U.card + W.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (tresCard ..) _)
  obtain ⟨F,hf,free⟩ := hr Z (by unfold d r at *; omega)
  obtain ⟨p,fw⟩ := disjoint_union_right.mp free
  obtain ⟨q,fu⟩ := disjoint_union_right.mp p
  obtain ⟨avoid,tail⟩ := disjoint_union_right.mp q
  have bc := Amplitud.recorte ub fu
  have ac := Amplitud.recorte wa fw
  exact final hp hr ha hc hb hg hf miss avoid tail
    (by unfold d r at *; omega) (by unfold d r at *; omega)

theorem column (hp : P7 H) (hr : Resiste H (3*m+1))
    (size : ∀ F ∈ H, F.card ≤ 4*m) : ColumnInput H m := by
  intro A ha C hc B hb _ _ cost both alt
  have pay : lower H A C B m := fun G hg free =>
    first hp hr size ha hc hb cost both alt hg free
  exact ⟨third hp hr size ha hc hb cost pay, pay,
    fun _ he free => second hp hr size ha hc hb cost both pay he free⟩

#print axioms third
#print axioms column
end FractionalDual.ColumnCore
