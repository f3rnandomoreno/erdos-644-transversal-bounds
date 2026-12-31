import BarrierCount

/-!
The numerical inversion bound survives on the Plasma AI example,
although its unrestricted seven-row property fails. No seven-row
assumption is used to prove this conclusion.
-/
namespace PairBarrier.Data
open Finset
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {L K : Finset (Finset α)} {F I O : Finset α}

/-- Numerical inversion for the example. I and O can be supersets of
the corresponding coordinates. Neither disjointness nor equality
with their exact supports is needed. -/
theorem inverse (rows : (L : Set (Finset α)) ⊆ M.family) (size : L.card ≤ 5)
    (cut : ProductCut L F I O)
    (alone : L.card=5 → ∀ y, y ∉ F → ∃ R ∈ L, R ≠ F ∧ y ∉ R) :
    16*m < I.card+O.card+min I.card O.card := by
  by_contra! small
  obtain ⟨sz,single⟩ := M.distinct rows size cut small
  have inter := M.no_pair rows single
  have meetF := inter F cut.row
  have sum := M.index_bound rows sz single
  let J := I ∩ (M.U ∩ F)
  let N := O ∩ (M.U \ F)
  let V := J ∪ N
  have jsub : J ⊆ F := inter_subset_right.trans inter_subset_right
  have nsub : N ⊆ M.U \ F := inter_subset_right
  have vsub : V ⊆ M.U :=
    union_subset (inter_subset_right.trans inter_subset_left) (nsub.trans sdiff_subset)
  have fsize := M.uniform (rows cut.row)
  have upper (x : α) (xu : x ∈ M.U) :
      3 ≤ (index L x).card + if x ∈ V then 1 else 0 := by
    have := two_missing cut (alone sz) meetF x
    by_cases h : (index L x).card=2
    · have act : x ∈ V := by
        rcases active cut inter h with ⟨xi,xf⟩|⟨xo,nf⟩
        · exact mem_union_left _ (mem_inter.mpr ⟨xi,mem_inter.mpr ⟨xu,xf⟩⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨xo,mem_sdiff.mpr ⟨xu,nf⟩⟩)
      simp [act,h]
    split <;> omega
  have tot : (∑ x ∈ M.U, (if x ∈ V then 1 else 0)) = V.card := by
    rw [← card_filter]
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun p => ⟨vsub p,p⟩⟩
  have u := sum_le_sum (s:=M.U) upper
  rw [sum_const,Nat.nsmul_eq_mul,M.cu,sum_add_distrib,tot] at u
  have jlim := card_le_card jsub
  have ilim := card_le_card (show J ⊆ I from inter_subset_left)
  have nlim := card_le_card nsub
  have olim := card_le_card (show N ⊆ O from inter_subset_left)
  have vlim : V.card ≤ J.card + N.card := card_union_le _ _
  have fmin := M.big (rows cut.row)
  have eq := card_sdiff_add_card_inter M.U F
  rw [M.cu] at eq
  have := M.pos
  have jf : J=F := eq_of_subset_of_card_le jsub (by omega)
  apply forbid_equality cut sz meetF
    (fun R r => fsize.trans (M.uniform (rows r)).symm)
  intro x xf
  have xj : x ∈ J := jf.symm ▸ xf
  have xv : x ∈ V := mem_union_left _ xj
  have xu := vsub xv
  have := two_missing cut (alone sz) meetF x
  by_contra h
  have st : 3 < (index L x).card + if x ∈ V then 1 else 0 := by rw [ite_eq_left xv]; omega
  have s := sum_lt_sum (s:=M.U) upper ⟨x,xu,st⟩
  rw [sum_const,Nat.nsmul_eq_mul,M.cu,sum_add_distrib,tot] at s
  omega

/-- K is the support of the initial four positions. Its common
intersection is empty. The fifth row is independent in the covering
graph of K. Its covering pairs lie in I × O, up to order. -/
theorem inverse_four (rows : (K : Set (Finset α)) ⊆ M.family) (size : K.card ≤ 4)
    (empty : ∀ x, ∃ R ∈ K, x ∉ R) (f : F ∈ M.family)
    (indep : ∀ x ∈ F, ∀ y ∈ F, ¬ ∀ R ∈ K, x ∈ R ∨ y ∈ R)
    (prod : ∀ x ∈ F, ∀ y, y ∉ F → (∀ R ∈ K, x ∈ R ∨ y ∈ R) → x ∈ I ∧ y ∈ O) :
    16*m < I.card+O.card+min I.card O.card := by
  apply M.inverse (L:=insert F K) (F:=F)
  · intro R r
    rcases mem_insert.mp r with rfl|v
    · exact f
    · exact rows v
  · have := card_insert_le F K
    omega
  · refine ⟨mem_insert_self _ _,?_,?_⟩
    · intro x xf y yf cover
      exact indep x xf y yf (fun _ z => cover _ (mem_insert_of_mem z))
    · intro x xf y ny cover
      exact prod x xf y ny (fun _ z => cover _ (mem_insert_of_mem z))
  · intro sz y _
    obtain ⟨R,r,n⟩ := empty y
    have ne : R ≠ F := by
      rintro rfl
      rw [insert_eq_of_mem r] at sz
      omega
    exact ⟨R,mem_insert_of_mem r,ne,n⟩

#print axioms inverse
#print axioms inverse_four
end PairBarrier.Data
