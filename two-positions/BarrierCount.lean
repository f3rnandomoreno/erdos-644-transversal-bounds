import BarrierSplit

/-!
Cost of the omitted incidences on the core of the fixed-pair example.
One reference and four base rows omit at most 41m incidences.
A point omitted by only two of the rows must be in the given product.
-/
namespace PairBarrier.Data
open Finset
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {L : Finset (Finset α)} {F I O : Finset α}

private theorem exceptional (rows : (L : Set (Finset α)) ⊆ M.family) (size : L.card=5)
    (single : ¬(M.A ∈ L ∧ M.B ∈ L)) :
    ∃ R ∈ L, ∀ S ∈ L.erase R, M.Base S := by
  by_cases a : M.A ∈ L
  · refine ⟨M.A,a,?_⟩
    intro S s
    obtain ⟨na,r⟩ := mem_erase.mp s
    exact M.base_of (rows r) na (by rintro rfl; exact single ⟨a,r⟩)
  by_cases b : M.B ∈ L
  · refine ⟨M.B,b,?_⟩
    intro S s
    obtain ⟨nb,r⟩ := mem_erase.mp s
    exact M.base_of (rows r) (by rintro rfl; exact a r) nb
  obtain ⟨R,r⟩ := card_pos.mp (show 0<L.card by omega)
  refine ⟨R,r,?_⟩
  intro S s
  have t := (mem_erase.mp s).2
  exact M.base_of (rows t) (by rintro rfl; exact a t) (by rintro rfl; exact b t)

theorem index_bound (rows : (L : Set (Finset α)) ⊆ M.family) (size : L.card=5)
    (single : ¬(M.A ∈ L ∧ M.B ∈ L)) :
    (∑ x ∈ M.U, (index L x).card) ≤ 41*m := by
  have e : (∑ x ∈ M.U, (index L x).card) = ∑ R ∈ L, (M.U \ R).card := by
    unfold index
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro R _
    rw [← card_filter]
    congr 1
    ext
    simp
  obtain ⟨R,r,rest⟩ := M.exceptional rows size single
  rw [e,← add_sum_erase L _ r]
  have z := M.big (rows r)
  have := card_sdiff_add_card_inter M.U R
  rw [M.cu] at this
  have p := sum_const_nat (s:=L.erase R) (m:=8*m) (f:=fun S => (M.U \ S).card)
    (fun S s => M.omitted (rest S s))
  rw [card_erase_of_mem r,size] at p
  omega

theorem two_missing (cut : ProductCut L F I O)
    (alone : ∀ y, y ∉ F → ∃ R ∈ L, R ≠ F ∧ y ∉ R)
    (inter : ∀ R ∈ L, (F ∩ R).Nonempty) (x : α) : 2 ≤ (index L x).card := by
  by_contra! h
  have one := card_le_one.mp (show (index L x).card≤1 by omega)
  by_cases xf : x ∈ F
  · by_cases s : (index L x).Nonempty
    · obtain ⟨R,r⟩ := s
      obtain ⟨y,yr⟩ := inter R (mem_filter.mp r).1
      apply cut.independent x xf y (mem_inter.mp yr).1
      intro S sl
      apply or_iff_not_imp_left.mpr
      intro ns
      exact one R r S (mem_filter.mpr ⟨sl,ns⟩) ▸ (mem_inter.mp yr).2
    exact cut.independent x xf x xf (fun R rl => Or.inl (by
      by_contra nr
      exact s ⟨R,mem_filter.mpr ⟨rl,nr⟩⟩))
  obtain ⟨R,r,ne,nx⟩ := alone x xf
  exact ne (one R (mem_filter.mpr ⟨r,nx⟩) F (mem_filter.mpr ⟨cut.row,xf⟩))

theorem active (cut : ProductCut L F I O)
    (inter : ∀ R ∈ L, ∀ S ∈ L, (R ∩ S).Nonempty)
    {x : α} (small : (index L x).card=2) : (x ∈ I ∧ x ∈ F) ∨ (x ∈ O ∧ x ∉ F) := by
  obtain ⟨R,S,_,e⟩ := card_eq_two.mp small
  have rl := (mem_filter.mp (show R ∈ index L x by rw [e]; simp)).1
  have sl := (mem_filter.mp (show S ∈ index L x by rw [e]; simp)).1
  obtain ⟨y,yr⟩ := inter R rl S sl
  have hit : ∀ G ∈ L, x ∈ G ∨ y ∈ G := by
    intro G g
    apply or_iff_not_imp_left.mpr
    intro n
    have := show G ∈ index L x from mem_filter.mpr ⟨g,n⟩
    simp only [e,mem_insert,mem_singleton] at this
    rcases this with rfl|rfl
    · exact (mem_inter.mp yr).1
    · exact (mem_inter.mp yr).2
  by_cases xf : x ∈ F
  · have ny : y ∉ F := fun yf => cut.independent x xf y yf hit
    exact Or.inl ⟨(cut.product x xf y ny hit).1,xf⟩
  have yf := (hit F cut.row).resolve_left xf
  exact Or.inr ⟨(cut.product y yf x xf (fun _ q => (hit _ q).symm)).2,xf⟩

#print axioms index_bound
#print axioms two_missing
#print axioms active
end PairBarrier.Data
