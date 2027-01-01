import EscapePalette

/-!
Large sets of replies with disjoint exterior parts arise from
single-point extensions of one core trace.
Research directed by Fernando Moreno Ruiz.
-/
namespace Escape.Palette
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ} (P : Palette α m)
variable {V R Z Y : Finset α}

theorem centre (big : 108*m+1 ≤ V.card) :
    ∃ R ⊆ V, R.card+1=108*m ∧ ∀ i, 2 ≤ (P.A i \ R).card := by
  have pos := P.pos
  obtain ⟨W,wv,cw⟩ := exists_subset_card_eq big
  by_cases bad : ∃ i, (P.A i \ W).card < 2
  · obtain ⟨i,hi⟩ := bad
    have split := card_sdiff_add_card_inter (P.A i) W
    rw [P.half i] at split
    obtain ⟨B,hb,cb⟩ := exists_subset_card_eq (s:=P.A i ∩ W) (n:=2) (by omega)
    have bw : B ⊆ W := hb.trans inter_subset_right
    refine ⟨W \ B,sdiff_subset.trans wv,by rw [card_sdiff_of_subset bw]; omega,?_⟩
    intro j
    by_cases ij : i=j
    · subst j
      have sub : B ⊆ P.A i \ (W \ B) := by
        intro x h
        exact mem_sdiff.mpr ⟨(mem_inter.mp (hb h)).1,fun e => (mem_sdiff.mp e).2 h⟩
      have := card_le_card sub
      omega
    by_contra! no
    have sub : P.A i ∪ P.A j ⊆ W ∪ (P.A i \ W) ∪ (P.A j \ (W \ B)) := by
      intro x hx
      simp only [mem_sdiff,mem_union] at hx ⊢
      tauto
    have k := (card_le_card sub).trans (tresCard _ _ _)
    rw [P.dist i j ij] at k
    omega
  push Not at bad
  obtain ⟨R,rw',cr⟩ := exists_subset_card_eq (s:=W) (n:=108*m-1) (by omega)
  refine ⟨R,rw'.trans wv,by omega,fun i => (bad i).trans ?_⟩
  exact card_le_card (sdiff_subset_sdiff (Subset.refl _) rw')

theorem validInsert (ru : R ⊆ P.U) (cr : R.card+1=108*m)
    (miss : ∀ i, 2 ≤ (P.A i \ R).card) {x : α} (xr : x ∈ P.U \ R) :
    Valid m P.U P.A (insert x R) := by
  obtain ⟨xu,n⟩ := mem_sdiff.mp xr
  refine .inl ⟨insert_subset xu ru,by rw [card_insert_of_notMem n]; omega,?_⟩
  intro i h
  have sub : P.A i \ R ⊆ {x} := by
    intro y hy
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    exact mem_singleton.mpr ((mem_insert.mp (h a)).resolve_right b)
  have := card_le_card sub
  rw [card_singleton] at this
  have := miss i
  omega

omit [DecidableEq α] in
theorem lowerSum {ι : Type*} {L : Finset ι} {f : ι → ℕ} {a : ℕ}
    (low : ∀ i ∈ L, a ≤ f i) : L.card*a ≤ ∑ i ∈ L, f i := by
  have := sum_le_sum (f:=fun _ => a) low
  rw [sum_const_nat (m:=a) (by intro _ _; rfl)] at this
  exact this

theorem mass {ι : Type*} {L : Finset ι} {p : ι → Finset α}
    (di : (L : Set ι).PairwiseDisjoint p) (Y : Finset α) :
    (∑ i ∈ L, (p i ∩ Y).card) ≤ Y.card := by
  have di' : (L : Set ι).PairwiseDisjoint (fun i => p i ∩ Y) := by
    intro i hi j hj ne
    exact (di hi hj ne).mono inter_subset_left inter_subset_left
  rw [← card_biUnion di']
  apply card_le_card
  intro x hx
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
  exact (mem_inter.mp h).2

theorem fan (space : 108*m+1 ≤ (P.U \ Z).card) :
    ∃ L : Finset α, ∃ E : α → Finset α,
      92*m+1 ≤ L.card+Z.card ∧ (L : Set α).PairwiseDisjoint (fun i => E i \ P.U) ∧
      ∀ i ∈ L, E i ∈ P.H ∧ Disjoint (E i) Z ∧ (E i \ P.U).card=12*m := by
  classical
  let V := P.U \ Z
  obtain ⟨R,rv,cr,miss⟩ := P.centre space
  have ru : R ⊆ P.U := rv.trans sdiff_subset
  let B := V \ R
  let p := fun i => P.petal (insert i R)
  let E := fun i => insert i R ∪ p i
  have sub : B ⊆ P.U \ R := sdiff_subset_sdiff sdiff_subset (Subset.refl _)
  have di : (B : Set α).PairwiseDisjoint p := by
    intro i hi j hj ne
    exact P.swap R ru cr i (sub hi) j (sub hj) ne
  let L := B.filter (fun i => Disjoint (p i) Z)
  let N := B.filter (fun i => ¬ Disjoint (p i) Z)
  have member : ∀ i ∈ B, E i ∈ P.H ∧ E i \ P.U=p i ∧ (p i).card=12*m := by
    intro i hi
    have ok := P.validInsert ru cr miss (sub hi)
    have outside := P.dis _ ok
    have inc := (P.basic ok).1
    have val := P.total _ ok
    have ir := (mem_sdiff.mp (sub hi)).2
    rw [card_insert_of_notMem ir] at val
    refine ⟨⟨_,ok,rfl⟩,?_,by unfold p; omega⟩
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
      obtain ⟨ib,fail⟩ := mem_filter.mp hi
      obtain ⟨x,g,h⟩ := not_disjoint_iff.mp fail
      have ok := P.validInsert ru cr miss (sub ib)
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨g,mem_sdiff.mpr ⟨h,disjoint_left.mp (P.dis _ ok) g⟩⟩⟩
    simpa using (lowerSum low).trans (mass nd (Z \ P.U))
  refine ⟨L,E,?_,?_,?_⟩
  · have eq : L.card+N.card=B.card := card_filter_add_card_filter_not _
    have count : B.card+R.card=V.card := card_sdiff_add_card_eq_card rv
    have zi := card_sdiff_add_card_inter Z P.U
    rw [inter_comm Z P.U] at zi
    have sz := card_sdiff_add_card_inter P.U Z
    have := P.size
    unfold V at count
    omega
  · intro i hi j hj ne
    have ib := (mem_filter.mp hi).1
    have jb := (mem_filter.mp hj).1
    change Disjoint (E i \ P.U) (E j \ P.U)
    rw [(member i ib).2.1,(member j jb).2.1]
    exact di ib jb ne
  intro i hi
  obtain ⟨ib,diz⟩ := mem_filter.mp hi
  obtain ⟨h,eq,c⟩ := member i ib
  have iv : insert i R ⊆ P.U \ Z := insert_subset (mem_sdiff.mp ib).1 rv
  exact ⟨h,disjoint_union_left.mpr ⟨sdiff_disjoint.mono_left iv,diz⟩,by rw [eq,c]⟩

#print axioms fan
end Escape.Palette
