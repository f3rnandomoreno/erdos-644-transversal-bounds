import ReviewDeletion

/- The deletion family leaves at least 16m+1 disjoint exterior parts
unless the veto consists of exactly 92m points of the core. The counting
step reuses lowerSum and mass from the original EscapeFan module.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Palette
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ} (P : Palette α m)
variable {V R W L Z Y : Finset α}

theorem deletion_family (cost : Z.card ≤ 92*m) (space : 108*m+1 ≤ (P.U \ Z).card) :
    ∃ B : Finset α, ∃ E : α → Finset α,
      16*m+1 ≤ B.card ∧ (B : Set α).PairwiseDisjoint (fun i => E i \ P.U) ∧
      ∀ i ∈ B, E i ∈ P.H ∧ Disjoint (E i) Z ∧ (E i \ P.U).card=12*m := by
  classical
  obtain ⟨W,wv,cw,L,lw,len,ok⟩ := P.deletion_pool cost space
  let p := fun i => P.petal (W.erase i)
  let E := fun i => W.erase i ∪ p i
  have wu := wv.trans (show P.U \ Z ⊆ P.U from sdiff_subset)
  have di : (L : Set α).PairwiseDisjoint p := P.deletion_disjoint wu cw lw
  let B := L.filter (fun i => Disjoint (p i) Z)
  let N := L.filter (fun i => ¬ Disjoint (p i) Z)
  have member : ∀ i ∈ L, E i ∈ P.H ∧ E i \ P.U=p i ∧ (p i).card=12*m := by
    intro i hi
    have outside := P.dis _ (ok i hi)
    have inc := (P.basic (ok i hi)).1
    have val := P.total _ (ok i hi)
    rw [card_erase_of_mem (lw hi)] at val
    refine ⟨⟨_,ok i hi,rfl⟩,?_,by unfold p; omega⟩
    ext x
    have nc := @inc x
    have ne : x ∈ p i → x ∉ P.U := fun h => disjoint_left.mp outside h
    simp only [E,mem_union,mem_sdiff]
    tauto
  have small : N.card ≤ (Z \ P.U).card := by
    have nd : (N : Set α).PairwiseDisjoint p :=
      fun _ hi _ hj ne => di (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne
    have low : ∀ i ∈ N, 1 ≤ (p i ∩ (Z \ P.U)).card := by
      intro i hi
      obtain ⟨il,fail⟩ := mem_filter.mp hi
      obtain ⟨x,g,h⟩ := not_disjoint_iff.mp fail
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨g,mem_sdiff.mpr
        ⟨h,disjoint_left.mp (P.dis _ (ok i il)) g⟩⟩⟩
    simpa using (lowerSum low).trans (mass nd (Z \ P.U))
  refine ⟨B,E,?_,?_,?_⟩
  · have eq : B.card+N.card=L.card := card_filter_add_card_filter_not _
    omega
  · intro i hi j hj ne
    have il := (mem_filter.mp hi).1
    have jl := (mem_filter.mp hj).1
    change Disjoint (E i \ P.U) (E j \ P.U)
    rw [(member i il).2.1,(member j jl).2.1]
    exact di il jl ne
  intro i hi
  obtain ⟨il,diz⟩ := mem_filter.mp hi
  obtain ⟨h,eq,c⟩ := member i il
  have iv : W.erase i ⊆ P.U \ Z := (erase_subset _ _).trans wv
  exact ⟨h,disjoint_union_left.mpr ⟨sdiff_disjoint.mono_left iv,diz⟩,by rw [eq,c]⟩

theorem deletion_reply {b : ℕ} (cost : Z.card ≤ 92*m)
    (space : 108*m+1 ≤ (P.U \ Z).card)
    (room : (Y \ P.U).card < (16*m+1)*b) :
    ∃ F ∈ P.H, Disjoint F Z ∧ 12*m+1 ≤ (F \ Y).card + b ∧
      120*m ≤ (Y ∩ P.U).card + (F \ Y).card + (F \ P.U).card ∧
      (F \ P.U).card = 12*m := by
  obtain ⟨B,E,c,di,all⟩ := P.deletion_family cost space
  have ex : ∃ i ∈ B, ((E i \ P.U) ∩ (Y \ P.U)).card < b := by
    by_contra! no
    exact room.not_ge ((Nat.mul_le_mul_right b c).trans ((lowerSum no).trans (mass di (Y \ P.U))))
  obtain ⟨i,hi,small⟩ := ex
  obtain ⟨e,d,ce⟩ := all i hi
  have val := card_sdiff_add_card_inter (E i \ P.U) (Y \ P.U)
  have h : ((E i \ P.U) \ (Y \ P.U)) ⊆ E i \ Y := by
    intro x hx
    simp only [mem_sdiff] at hx ⊢
    tauto
  have sub : E i ⊆ (Y ∩ P.U) ∪ (E i \ Y) ∪ (E i \ P.U) := by
    intro x hx
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have size := (card_le_card sub).trans (tresCard _ _ _)
  rw [P.uniform _ e] at size
  exact ⟨E i,e,d,by have := card_le_card h; omega,size,ce⟩

#print axioms deletion_family
#print axioms deletion_reply
end Escape.Palette
