import BarrierLow

/-!
One prescribed reference can be retained in a failing seven-row list.
The six omissions use the stars and perfect matchings of K4 from
Plasma AI, with unequal block sizes to cover every positive rank parameter.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura Amplitud
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {R : Lista α}

private theorem split_part (V : Finset α) (t : ℕ) (h : t ≤ V.card) :
    ∃ B C, V = B ∪ C ∧ B.card=t ∧ C.card=V.card-t := by
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq h
  exact ⟨B,V \ B,(union_sdiff_of_subset hb).symm,cb,
    by rw [card_sdiff_of_subset hb,cb]⟩

private theorem masks :
    ∃ V : Lista α, (∀ i, (V i).card ≤ 8*m) ∧
      ∀ x ∈ M.X, ∀ y ∈ M.U, ∃ i, x ∈ V i ∧ y ∈ V i := by
  obtain ⟨P,Q₁,ex,cp,cq₁⟩ := split_part M.X (3*m) (by rw [M.cx]; omega)
  rw [M.cx] at cq₁
  obtain ⟨Q,R₁,eq,cq,cr₁⟩ := split_part Q₁ (2*m) (by omega)
  obtain ⟨R,S,er,cr,cs⟩ := split_part R₁ (2*m) (by omega)
  obtain ⟨U,V₁,ey,cu,cv₁⟩ := split_part M.Y (3*m) (by rw [M.cy]; omega)
  rw [M.cy] at cv₁
  obtain ⟨V,W,ev,cv,cw⟩ := split_part V₁ (3*m) (by omega)
  let L : Lista α := lista (P ∪ Q ∪ U) (R ∪ S ∪ U) (P ∪ R ∪ V)
    (Q ∪ S ∪ V) (P ∪ S ∪ W) (Q ∪ R ∪ W)
  have size (i : Idx) : (L i).card ≤ 8*m := by
    fin_cases i <;> apply (tresCard _ _ _).trans <;> omega
  refine ⟨L,size,?_⟩
  intro x hx y hy
  rw [ex,eq,er] at hx
  rw [Data.U,ex,eq,er,ey,ev] at hy
  by_contra! no
  have a := no 0
  have b := no 1
  have c := no 2
  have d := no 3
  have e := no 4
  have f := no 5
  simp [L,lista] at a b c d e f hx hy
  grind

/-- A point outside U can be replaced by any chosen base point as
far as membership in base rows is concerned. -/
private theorem replace {S : Finset α} (pos : S.Nonempty) (x : α)
    (condition : x ∈ M.U → x ∈ S) :
    ∃ z ∈ S, ∀ C, M.Base C → x ∈ C → z ∈ C := by
  by_cases h : x ∈ M.U
  · exact ⟨x,condition h,fun _ _ p => p⟩
  obtain ⟨z,p⟩ := pos
  exact ⟨z,p,fun _ c u => (h (c.1 u)).elim⟩

theorem one_A : ∃ J : Finset (Finset α), J.card = 6 ∧ (∀ F ∈ J, M.Base F) ∧
    (insert M.A J).card = 7 ∧ ¬ Covered (insert M.A J) := by
  obtain ⟨V,small,mask⟩ := M.masks
  choose C base dis using fun i => M.choose (small i)
  let J := (univ : Finset Idx).image C
  have all (F : Finset α) (p : F ∈ J) : M.Base F := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp p
    exact base i
  have no : ¬ Covered (insert M.A J) := by
    rintro ⟨x,y,cov⟩
    have ban (u v : α) (a : u ∈ M.A) (hit : ∀ F ∈ J, u ∈ F ∨ v ∈ F) : False := by
      have xp : M.X.Nonempty := card_pos.mp (by rw [M.cx]; have := M.pos; omega)
      have up : M.U.Nonempty := xp.mono subset_union_left
      obtain ⟨u',ux,transfer⟩ := M.replace xp u (by
        intro h
        have := mem_inter.mpr (show u ∈ M.U ∧ u ∈ M.A from ⟨h,a⟩)
        rwa [M.au] at this)
      obtain ⟨v',vu,transfer'⟩ := M.replace up v (fun h => h)
      obtain ⟨i,ui,vi⟩ := mask u' ux v' vu
      rcases hit (C i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩) with h|h
      · exact disjoint_left.mp (dis i) (transfer _ (base i) h) ui
      · exact disjoint_left.mp (dis i) (transfer' _ (base i) h) vi
    rcases cov M.A (mem_insert_self _ _) with h|h
    · exact ban x y h (fun F p => cov F (mem_insert_of_mem p))
    · exact ban y x h (fun F p => (cov F (mem_insert_of_mem p)).symm)
  have sub : (↑(insert M.A J) : Set (Finset α)) ⊆ M.family := by
    intro F v
    rcases mem_insert.mp v with rfl|u
    · exact M.memA
    · exact Or.inr (Or.inr (all _ u))
  have large : 6 < (insert M.A J).card := by
    by_contra! h
    exact no (M.six _ sub h)
  have smallJ : J.card ≤ 6 := card_image_le.trans seis.le
  have upper := card_insert_le M.A J
  exact ⟨J,by omega,all,by omega,no⟩

theorem one_B : ∃ J : Finset (Finset α), J.card = 6 ∧ (∀ F ∈ J, M.Base F) ∧
    (insert M.B J).card = 7 ∧ ¬ Covered (insert M.B J) := by
  simpa only [swap_base,swap_A] using M.swap.one_A

theorem retain_one (rows : ∀ i, R i ∈ M.family) (few : 5*load R ≤ 10*m) (i : Idx) :
    ∃ J : Finset (Finset α), J.card = 6 ∧ (∀ F ∈ J, M.Base F) ∧
      (insert (R i) J).card = 7 ∧ ¬ Covered (insert (R i) J) := by
  rcases M.bases_excluded rows few i with e|e
  · rw [e]
    exact M.one_A
  · rw [e]
    exact M.one_B

theorem not_seven : ¬ P7 M.family := by
  intro hp
  obtain ⟨J,_,base,sz,no⟩ := M.one_A
  apply no
  apply hp _ _ sz.le
  intro F v
  rcases mem_insert.mp v with rfl|u
  · exact M.memA
  · exact Or.inr (Or.inr (base _ u))

#print axioms one_A
#print axioms retain_one
#print axioms not_seven
end PairBarrier.Data
