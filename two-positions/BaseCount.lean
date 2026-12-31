import BasePair

/-!
Complete classification of the two-base direction at load at most 8m.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura Amplitud
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {Z : Finset α} {L : Finset (Finset α)}
variable {R : Lista α} {i j : Idx}

/-- Two specified base positions leave no budget for a third base
position or for a degree below three in U. -/
theorem tight_positions (rows : ∀ l, R l ∈ M.family)
    (low : load R ≤ 8*m) (ij : i≠j) (a : M.Base (R i)) (b : M.Base (R j)) :
    (∀ x∈M.U, 3 ≤ (occ R x).card) ∧
    ∀ l, i≠l → j≠l → ¬ M.Base (R l) := by
  let V := (univ.erase i).erase j
  have ji : j ∈ (univ : Finset Idx).erase i := mem_erase.mpr ⟨ij.symm,mem_univ _⟩
  have cv : V.card = 4 := by
    unfold V
    rw [card_erase_of_mem ji,card_erase_of_mem (mem_univ i),seis]
  have sub : ∑ l ∈ V, 9*m ≤ ∑ l ∈ V, (M.U ∩ R l).card :=
    sum_le_sum (fun l _ => M.big (rows l))
  rw [sum_const,Nat.nsmul_eq_mul,cv] at sub
  have all := degree_bound R M.U
  have eq : (∑ l : Idx, (M.U ∩ R l).card) =
      10*m + (10*m + ∑ l ∈ V, (M.U ∩ R l).card) := by
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ ji,
      inter_eq_right.mpr a.1,a.2,inter_eq_right.mpr b.1,b.2]
  rw [eq,M.cu] at all
  have exact_count : (∑ l ∈ V, (M.U ∩ R l).card)=4*(9*m) := by omega
  constructor
  · have total : (∑ l : Idx, (M.U ∩ R l).card) = ∑ x ∈ M.U, (occ R x).card := by
      simp only [occ,card_filter]
      rw [sum_comm (s:=M.U)]
      apply sum_congr rfl
      intro l _
      have z : M.U ∩ R l = M.U.filter (fun x => x ∈ R l) := by ext; simp
      rw [z,card_filter]
    intro x h
    by_contra! less
    have split : (∑ y ∈ M.U, (occ R y).card) <
        ∑ y ∈ M.U, (3 + ((occ R y).card - 3)) := by
      apply sum_lt_sum (fun _ _ => by omega)
      exact ⟨x,h,by omega⟩
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,M.cu] at split
    have cap := mass_bound R M.U
    unfold mass at cap
    omega
  intro l il jl bl
  have lv : l ∈ V := mem_erase.mpr ⟨jl.symm,mem_erase.mpr ⟨il.symm,mem_univ _⟩⟩
  have strict : (∑ _l ∈ V, 9*m) < ∑ k ∈ V, (M.U ∩ R k).card := by
    apply sum_lt_sum (fun k _ => M.big (rows k))
    refine ⟨l,lv,?_⟩
    rw [inter_eq_right.mpr bl.1,bl.2]
    have := M.pos
    omega
  rw [sum_const,Nat.nsmul_eq_mul,cv] at strict
  omega

/-- If the base rows do not cover the whole base, any point missed
by both belongs to the half opposite a half contained in both. -/
theorem two_base_shape (rows : ∀ l, R l ∈ M.family)
    (low : load R ≤ 8*m) (ij : i≠j) (a : M.Base (R i)) (b : M.Base (R j)) :
    R i ∪ R j = M.U ∨ (M.X ⊆ R i ∧ M.X ⊆ R j) ∨ (M.Y ⊆ R i ∧ M.Y ⊆ R j) := by
  obtain ⟨deg,no⟩ := M.tight_positions rows low ij a b
  by_cases cover : M.U ⊆ R i ∪ R j
  · exact .inl (Subset.antisymm (union_subset a.1 b.1) cover)
  obtain ⟨x,xu,nx⟩ := not_subset.mp cover
  have ni : x ∉ R i := fun h => nx (mem_union_left _ h)
  have nj : x ∉ R j := fun h => nx (mem_union_right _ h)
  have same {y : α} (yu : y ∈ M.U) (op : (x ∈ M.A ∧ y ∈ M.B) ∨ (x ∈ M.B ∧ y ∈ M.A)) :
      y ∈ R i ∧ y ∈ R j := by
    have dis : Disjoint (occ R x) (occ R y) := by
      refine disjoint_left.mpr ?_
      intro l p q
      have xl := mem_occ.mp p
      have yl := mem_occ.mp q
      have il : i≠l := fun h => ni (h.symm ▸ xl)
      have jl : j≠l := fun h => nj (h.symm ▸ xl)
      have xa : x ∈ M.A → x ∈ M.B → False := fun u v => disjoint_left.mp M.sep u v
      have ya : y ∈ M.A → y ∈ M.B → False := fun u v => disjoint_left.mp M.sep u v
      rcases rows l with e|e|g
      · rw [e] at xl yl
        exact op.elim (fun h => ya yl h.2) (fun h => xa xl h.1)
      · rw [e] at xl yl
        exact op.elim (fun h => xa h.1 xl) (fun h => ya h.2 yl)
      exact no l il jl g
    have eq : occ R x ∪ occ R y = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_union_of_disjoint dis,seis]
      have := deg x xu
      have := deg y yu
      omega
    have covered (l : Idx) (miss : x ∉ R l) : y ∈ R l := by
      have h : l ∈ occ R x ∪ occ R y := by rw [eq]; exact mem_univ _
      exact mem_occ.mp ((mem_union.mp h).resolve_left (fun q => miss (mem_occ.mp q)))
    exact ⟨covered i ni,covered j nj⟩
  rcases mem_union.mp xu with xx|xy
  · have all {y : α} (h : y∈M.Y) := same (mem_union_right _ h)
      (.inl ⟨mem_union_left _ xx,mem_union_left _ h⟩)
    exact .inr (.inr ⟨fun _ h => (all h).1,fun _ h => (all h).2⟩)
  have all {y : α} (h : y∈M.X) := same (mem_union_left _ h)
    (.inr ⟨mem_union_left _ xy,mem_union_left _ h⟩)
  exact .inr (.inl ⟨fun _ h => (all h).1,fun _ h => (all h).2⟩)

/-- At the sharp load even two distinct bases cannot be the retained
pair in a failure. -/
theorem retain_bases (rows : ∀ l, R l ∈ M.family)
    (low : load R ≤ 8*m) (a : M.Base (R i)) (b : M.Base (R j))
    (sub : (L : Set (Finset α)) ⊆ M.family) (size : L.card≤5) :
    Covered (insert (R i) (insert (R j) L)) := by
  by_cases eq : i=j
  · rw [eq,insert_idem]
    apply M.six _ _ ((card_insert_le _ _).trans (by omega))
    intro F h
    rcases mem_insert.mp h with rfl|u
    · exact rows j
    exact sub u
  rcases M.two_base_shape rows low eq a b with join|⟨xi,xj⟩|⟨yi,yj⟩
  · exact M.complementary_pair a b join sub size
  · exact M.whole_half_pair (.inl xi) (.inl xj) sub size
  exact M.whole_half_pair (.inr yi) (.inr yj) sub size

theorem trim_bases (rows : ∀ l, R l ∈ M.trim Z)
    (low : load R ≤ 8*m) (a : M.Base (R i)) (b : M.Base (R j))
    (sub : (L : Set (Finset α)) ⊆ M.trim Z) (size : L.card≤5) :
    Covered (insert (R i) (insert (R j) L)) :=
  M.retain_bases (R:=R) (fun l => (rows l).1) low a b (fun _ h => (sub h).1) size

#print axioms tight_positions
#print axioms two_base_shape
#print axioms retain_bases
#print axioms trim_bases
end PairBarrier.Data
