import BarrierSix

/-!
The small-load lists have exactly three copies of each reference.
All their points are live in the original six-row sense of Pressure.
-/
namespace PairBarrier
open Finset Seis Cobertura Amplitud
variable {α : Type*} [DecidableEq α] {m : ℕ} {R : Lista α}

def wt (R : Lista α) (x : α) := (occ R x).card * ((occ R x).card-3)
def load (R : Lista α) := ∑ x ∈ base R, wt R x
def mass (R : Lista α) (V : Finset α) := ∑ x ∈ V, ((occ R x).card-3)

private theorem visits_all (R : Lista α) (V : Finset α) :
    (∑ i : Idx, (V ∩ R i).card) = ∑ x ∈ V, (occ R x).card := by
  simp only [occ,card_filter]
  rw [sum_comm (s:=V)]
  apply sum_congr rfl
  intro i _
  have f : V ∩ R i = V.filter (fun x => x ∈ R i) := by ext; simp
  rw [f,card_filter]

theorem mass_bound (R : Lista α) (V : Finset α) :
    4*mass R V ≤ load R := by
  have p := sum_le_sum (s:=V) (f:=fun x => 4*((occ R x).card-3)) (g:=wt R) (by
    intro x _
    unfold wt
    by_cases h : 4 ≤ (occ R x).card
    · exact Nat.mul_le_mul_right _ h
    · rw [show (occ R x).card-3 = 0 by omega]
      simp)
  have sub : ∑ x ∈ V, wt R x ≤ ∑ x ∈ base R, wt R x := by
    have e : (∑ x ∈ V, wt R x) = ∑ x ∈ V ∩ base R, wt R x := by
      refine (sum_subset inter_subset_left ?_).symm
      intro x hx hn
      have neg : x ∉ base R := fun h => hn (mem_inter.mpr ⟨hx,h⟩)
      have deg : (occ R x).card = 0 := by
        by_contra! h
        exact neg (en_base (by omega))
      simp [wt,deg]
    rw [e]
    exact sum_le_sum_of_subset inter_subset_right
  rw [← mul_sum] at p
  exact p.trans sub

theorem degree_bound (R : Lista α) (V : Finset α) :
    (∑ l : Idx, (V ∩ R l).card) ≤ 3*V.card + load R / 4 := by
  rw [visits_all]
  have pay := sum_le_sum (s:=V) (f:=fun x => (occ R x).card)
    (g:=fun x => 3 + ((occ R x).card-3)) (fun _ _ => by omega)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at pay
  have h := mass_bound R V
  unfold mass at h
  omega

def copies (R : Lista α) (F : Finset α) := univ.filter (fun i => R i = F)

theorem low_of_three (deg : ∀ x, (occ R x).card ≤ 3) : load R = 0 := by
  unfold load
  apply sum_eq_zero
  intro x _
  have := deg x
  simp [wt,show (occ R x).card-3 = 0 by omega]

namespace Data
variable (M : Data α m) {F : Finset α} {L : Finset (Finset α)}

def referenceList : Lista α := lista M.A M.A M.A M.B M.B M.B

theorem example_rows : ∀ i, M.referenceList i ∈ M.family := by
  intro i
  fin_cases i <;> first | exact M.memA | exact M.memB

theorem example_degree (x : α) : (occ M.referenceList x).card ≤ 3 := by
  have p : x ∈ M.A → x ∈ M.B → False := fun a b => disjoint_left.mp M.sep a b
  unfold referenceList
  rw [seisFilas]
  unfold grado ind
  split_ifs <;> first | omega | grind

theorem zero_minimum :
    Minima M.family M.referenceList ∧ (quad M.referenceList).card = 0 ∧ load M.referenceList = 0 := by
  have zero : (quad M.referenceList).card = 0 := by
    apply card_eq_zero.mpr
    ext x
    have := M.example_degree x
    simp only [es_quad,notMem_empty,iff_false]
    omega
  have ok : Corta M.family M.referenceList :=
    ⟨M.example_rows,fun x => (M.example_degree x).trans (by decide)⟩
  exact ⟨⟨ok,fun _ _ => zero.le.trans (Nat.zero_le _)⟩,zero,low_of_three M.example_degree⟩

theorem bases_sharp (rows : ∀ i, R i ∈ M.family) (few : load R < 4*m) (i : Idx) :
    R i = M.A ∨ R i = M.B := by
  by_contra! h
  have f := M.base_of (rows i) h.1 h.2
  have p := degree_bound R M.U
  rw [M.cu,← add_sum_erase _ _ (mem_univ i),inter_eq_right.mpr f.1,f.2] at p
  have l := sum_le_sum (s:=univ.erase i) (f:=fun _ => 9*m)
    (g:=fun j => (M.U ∩ R j).card) (fun j _ => M.big (rows j))
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem (mem_univ i),seis] at l
  omega

theorem bases_excluded (rows : ∀ i, R i ∈ M.family) (few : 5*load R ≤ 10*m) (i : Idx) :
    R i = M.A ∨ R i = M.B :=
  M.bases_sharp rows (by have := M.pos; omega) i

theorem small_copy (few : 5*load R ≤ 10*m) (f : F ∈ M.family) :
    (copies R F).card ≤ 3 := by
  by_contra! large
  have pay := mass_bound R F
  have per (x : α) (hx : x ∈ F) : 1 ≤ (occ R x).card - 3 := by
    have sub : copies R F ⊆ occ R x := by
      intro i h
      rw [mem_occ,(mem_filter.mp h).2]
      exact hx
    have := card_le_card sub
    omega
  have lo := sum_le_sum (s:=F) per
  rw [sum_const,Nat.nsmul_eq_mul,M.uniform f] at lo
  unfold mass at pay
  have := M.pos
  omega

theorem classify (rows : ∀ i, R i ∈ M.family) (few : 5*load R ≤ 10*m) :
    (∀ i, R i = M.A ∨ R i = M.B) ∧ (copies R M.A).card = 3 ∧ (copies R M.B).card = 3 := by
  have all := M.bases_excluded rows few
  have cov : (univ : Finset Idx) ⊆ copies R M.A ∪ copies R M.B := by
    intro i _
    simp only [copies,mem_union,mem_filter,mem_univ,true_and]
    exact all i
  have p := (card_le_card cov).trans (card_union_le _ _)
  rw [seis] at p
  have := M.small_copy few M.memA
  have := M.small_copy few M.memB
  exact ⟨all,by omega,by omega⟩

theorem degree (rows : ∀ i, R i ∈ M.family) (few : 5*load R ≤ 10*m) (x : α) :
    (occ R x).card = if x ∈ M.W then 3 else 0 := by
  obtain ⟨all,ca,cb⟩ := M.classify rows few
  by_cases a : x ∈ M.A
  · have b := disjoint_left.mp M.sep a
    have e : occ R x = copies R M.A := by
      ext i
      have := all i
      simp only [copies,mem_occ,mem_filter,mem_univ,true_and]
      grind
    rw [e,ca,ite_eq_left (show x ∈ M.W from mem_union_left _ a)]
  by_cases b : x ∈ M.B
  · have e : occ R x = copies R M.B := by
      ext i
      have := all i
      simp only [copies,mem_occ,mem_filter,mem_univ,true_and]
      grind
    rw [e,cb,ite_eq_left (show x ∈ M.W from mem_union_right _ b)]
  have e : occ R x = ∅ := by
    ext i
    have := all i
    simp only [mem_occ,notMem_empty,iff_false]
    grind
  have n : x ∉ M.W := by simp [W,a,b]
  rw [e,card_empty,ite_eq_right n]

theorem old_live (rows : ∀ i, R i ∈ M.family) (few : 5*load R ≤ 10*m) :
    pago R = ∅ ∧ vivos M.family R = M.W := by
  classical
  have pn : pago R = ∅ := by
    ext x
    have := M.degree rows few x
    simp only [paga,notMem_empty,iff_false]
    split at this <;> omega
  refine ⟨pn,?_⟩
  ext x
  constructor
  · intro hx
    have d := (mem_filter.mp hx).2.1
    rw [M.degree rows few x] at d
    split at d <;> first | assumption | omega
  intro h
  have d := M.degree rows few x
  rw [ite_eq_left h] at d
  refine mem_filter.mpr ⟨en_base (by omega),d,?_,?_⟩
  · rcases mem_union.mp h with a|b
    · obtain ⟨y,hy⟩ := M.bp
      refine ⟨y,?_⟩
      intro i
      rcases M.bases_excluded rows few i with e|e
      · exact Or.inl (e.symm ▸ a)
      · exact Or.inr (e.symm ▸ hy)
    · obtain ⟨y,hy⟩ := M.ap
      refine ⟨y,?_⟩
      intro i
      rcases M.bases_excluded rows few i with e|e
      · exact Or.inr (e.symm ▸ hy)
      · exact Or.inl (e.symm ▸ b)
  · rcases mem_union.mp h with a|b
    · exact ⟨M.A,M.memA,by simp [pn],a⟩
    · exact ⟨M.B,M.memB,by simp [pn],b⟩

theorem exterior_zero (rows : ∀ i, R i ∈ M.family) (few : 5*load R ≤ 10*m)
    {V : Lista α} (replies : ∀ i, V i ∈ M.family) :
    (∑ x ∈ base V \ vivos M.family R, wt V x) = 0 := by
  have sub : base V ⊆ M.W := by
    intro x h
    obtain ⟨i,_,p⟩ := mem_biUnion.mp h
    exact M.within (replies i) p
  rw [(M.old_live rows few).2,sdiff_eq_empty_iff_subset.mpr sub,sum_empty]

/-- Retention is counted by labelled positions. Equal retained rows count twice. -/
theorem retain_two (rows : ∀ i, R i ∈ M.family) (few : 5*load R ≤ 10*m)
    (i j : Idx) (sub : (L : Set (Finset α)) ⊆ M.family) (small : L.card ≤ 5) :
    Covered (insert (R i) (insert (R j) L)) := by
  have s : (↑(insert (R i) (insert (R j) L)) : Set (Finset α)) ⊆ M.family := by
    intro F v
    rcases mem_insert.mp v with rfl|v
    · exact rows i
    rcases mem_insert.mp v with rfl|v
    · exact rows j
    exact sub v
  by_cases eq : R i = R j
  · apply M.six _ s
    rw [eq,insert_idem]
    exact (card_insert_le _ _).trans (by omega)
  apply M.anchored s
  · have := card_insert_le (R i) (insert (R j) L)
    have := card_insert_le (R j) L
    omega
  all_goals
    simp only [mem_insert]
    have := M.bases_excluded rows few i
    have := M.bases_excluded rows few j
    grind

#print axioms zero_minimum
#print axioms classify
#print axioms old_live
#print axioms exterior_zero
#print axioms retain_two
end Data
end PairBarrier
