import TrimModel

/-!
The fixed six-veto test in the restricted reference family.
The stars and matching pattern is due to Plasma AI.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura Amplitud
variable {α : Type*} [DecidableEq α] {m T₀ : ℕ} (M : Data α m)
variable {W : Finset α} {V : Lista α}

def fixedPrice (m : ℕ) := (15*m+1)/2+(if m%4=2 then 1 else 0)

def Forces (W : Finset α) (V : Lista α) : Prop :=
  ∀ C : Lista α, (∀ i, M.Base (C i)) → (∀ i, C i ∈ M.trim W) →
    (∀ i, Disjoint (C i) (V i)) → ¬ Covered (insert M.A (univ.image C))

private theorem split_fixed (V : Finset α) (t : ℕ) (h : t ≤ V.card) :
    ∃ B C, V = B ∪ C ∧ B.card=t ∧ C.card=V.card-t := by
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq h
  exact ⟨B,V \ B,(union_sdiff_of_subset hb).symm,cb,
    by rw [card_sdiff_of_subset hb,cb]⟩

theorem balanced_masks :
    ∃ V : Lista α, (∀ i, (V i).card ≤ fixedPrice m) ∧
      ∀ x ∈ M.X, ∀ y ∈ M.U, ∃ i, x ∈ V i ∧ y ∈ V i := by
  obtain ⟨P,Q₁,ex,cp,cq₁⟩ := split_fixed M.X ((9*m)/4) (by rw [M.cx]; omega)
  rw [M.cx] at cq₁
  obtain ⟨Q,R₁,eq,cq,cr₁⟩ := split_fixed Q₁ ((9*m+1)/4) (by omega)
  obtain ⟨R,S,er,cr,cs⟩ := split_fixed R₁ ((9*m+2)/4) (by omega)
  obtain ⟨U,V₁,ey,cu,cv₁⟩ := split_fixed M.Y (3*m) (by rw [M.cy]; omega)
  rw [M.cy] at cv₁
  obtain ⟨V,W,ev,cv,cw⟩ := split_fixed V₁ (3*m) (by omega)
  let L : Lista α := lista (P ∪ Q ∪ U) (R ∪ S ∪ U) (P ∪ R ∪ V)
    (Q ∪ S ∪ V) (P ∪ S ∪ W) (Q ∪ R ∪ W)
  have size (i : Idx) : (L i).card ≤ fixedPrice m := by
    have spread : P.card ≤ Q.card ∧ Q.card ≤ R.card ∧ R.card ≤ S.card ∧
        R.card+S.card+3*m ≤ fixedPrice m := by
      unfold fixedPrice
      have h : m=4*(m/4) ∨ m=4*(m/4)+1 ∨ m=4*(m/4)+2 ∨ m=4*(m/4)+3 := by omega
      rcases h with z|z|z|z <;> split <;> lia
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
private theorem transf_fixed {S : Finset α} (pos : S.Nonempty) (x : α)
    (condition : x ∈ M.U → x ∈ S) :
    ∃ z ∈ S, ∀ C, M.Base C → x ∈ C → z ∈ C := by
  by_cases h : x ∈ M.U
  · exact ⟨x,condition h,fun _ _ p => p⟩
  obtain ⟨z,p⟩ := pos
  exact ⟨z,p,fun _ c u => (h (c.1 u)).elim⟩

theorem sufficient (mask : ∀ x∈M.X, ∀ y∈M.U, ∃ t, x∈V t ∧ y∈V t) :
    M.Forces W V := by
  intro C base _ dis
  let J := (univ : Finset Idx).image C
  have no : ¬ Covered (insert M.A J) := by
    rintro ⟨x,y,cov⟩
    have ban (u v : α) (a : u ∈ M.A) (hit : ∀ F ∈ J, u ∈ F ∨ v ∈ F) : False := by
      have xp : M.X.Nonempty := card_pos.mp (by rw [M.cx]; have := M.pos; omega)
      have up : M.U.Nonempty := xp.mono subset_union_left
      obtain ⟨u',ux,transfer⟩ := M.transf_fixed xp u (by
        intro h
        have := mem_inter.mpr (show u ∈ M.U ∧ u ∈ M.A from ⟨h,a⟩)
        rwa [M.au] at this)
      obtain ⟨v',vu,transfer'⟩ := M.transf_fixed up v (fun h => h)
      obtain ⟨i,ui,vi⟩ := mask u' ux v' vu
      rcases hit (C i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩) with h|h
      · exact disjoint_left.mp (dis i) (transfer _ (base i) h) ui
      · exact disjoint_left.mp (dis i) (transfer' _ (base i) h) vi
    rcases cov M.A (mem_insert_self _ _) with h|h
    · exact ban x y h (fun F p => cov F (mem_insert_of_mem p))
    · exact ban y x h (fun F p => (cov F (mem_insert_of_mem p)).symm)
  exact no


theorem necessary (good : M.Good W T₀) (small : T₀ ≤ 8*m)
    (cost : ∀ i, (V i).card ≤ T₀) (test : M.Forces W V) :
    ∀ x∈M.X, ∀ y∈M.U, ∃ t, x∈V t ∧ y∈V t := by
  intro x hx y hy
  by_contra! no
  have reply (i : Idx) : ∃ F, M.Base F ∧ F ∈ M.trim W ∧ Disjoint F (V i) ∧ (x∈F ∨ y∈F) := by
    have := M.pos
    have aux (z : α) (uz : z∈M.U) (nz : z∉V i) :
        ∃ F, M.Base F ∧ F ∈ M.trim W ∧ Disjoint F (V i) ∧ z∈F := by
      obtain ⟨F,b,f,has,di⟩ := M.trim_choose good.core good.size small (cost i)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨uz,nz⟩)) (by simp; omega)
      exact ⟨F,b,f,di,singleton_subset_iff.mp has⟩
    by_cases xi : x∈V i
    · obtain ⟨F,b,f,d,h⟩ := aux y hy (no i xi)
      exact ⟨F,b,f,d,.inr h⟩
    obtain ⟨F,b,f,d,h⟩ := aux x (mem_union_left _ hx) xi
    exact ⟨F,b,f,d,.inl h⟩
  choose C base rows dis hits using reply
  apply test C base rows dis
  refine ⟨x,y,?_⟩
  intro F h
  rcases mem_insert.mp h with rfl|u
  · exact .inl (mem_union_left _ hx)
  obtain ⟨i,_,rfl⟩ := mem_image.mp u
  exact hits i

theorem feasible (n : ℕ) (large : 3≤n) :
    fixedPrice (3*n) ≤ 23*n-1 := by
  unfold fixedPrice
  split <;> omega

#print axioms balanced_masks
#print axioms sufficient
#print axioms necessary
#print axioms feasible
end PairBarrier.Data
