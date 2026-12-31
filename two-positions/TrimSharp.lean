import TrimModel

/-!
Sharpness at load 8m. A single-reference failure and any one of its
six base rows determine a negative two-position test at the boundary.
This needs no size hypothesis on the trimming set.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura Amplitud
variable {α : Type*} [DecidableEq α] {m T₀ : ℕ} (M : Data α m)
variable {W F G A : Finset α} {J : Finset (Finset α)}

/-- Even an arbitrary restriction retaining F contains a base partner
covering U together with F. -/
theorem complementary_base (baseF : M.Base F) (f : F ∈ M.trim W) :
    ∃ G, M.Base G ∧ G ∈ M.trim W ∧ F ∪ G = M.U := by
  obtain ⟨x,h⟩ := f.2
  obtain ⟨xf,xw⟩ := mem_inter.mp h
  have v := M.omitted baseF
  have lo : insert x (M.U \ F) ⊆ M.U := insert_subset (baseF.1 xf) sdiff_subset
  have := card_insert_le x (M.U \ F)
  have pos := M.pos
  obtain ⟨G,inc,sub,cg⟩ := exists_subsuperset_card_eq (n:=10*m) lo (by omega)
    (by rw [M.cu]; omega)
  have bg : M.Base G := ⟨sub,cg⟩
  have g : G ∈ M.trim W := ⟨Or.inr (Or.inr bg),x,mem_inter.mpr ⟨inc (mem_insert_self _ _),xw⟩⟩
  refine ⟨G,bg,g,Subset.antisymm (union_subset baseF.1 sub) ?_⟩
  intro y hy
  by_cases yf : y ∈ F
  · exact mem_union_left _ yf
  exact mem_union_right _ (inc (mem_insert_of_mem (mem_sdiff.mpr ⟨hy,yf⟩)))

/-- The load is precisely four times the overlap of the two base rows. -/
theorem two_reference_load (f : M.Base F) (g : M.Base G) (join : F ∪ G = M.U) :
    let R := lista M.A M.A M.B M.B F G
    load R = 8*m ∧ (quad R).card=2*m ∧ ∀ x, (occ R x).card ≤ 4 := by
  let R := lista M.A M.A M.B M.B F G
  let S := F ∩ G
  have fg := card_union_add_card_inter F G
  rw [join,M.cu,f.2,g.2] at fg
  have sz : S.card=2*m := by unfold S; omega
  have deg (x : α) : (x ∈ S → (occ R x).card=4) ∧ (x ∉ S → (occ R x).card≤3) := by
    have dis : x ∈ M.A → x ∈ M.B → False := fun a b => disjoint_left.mp M.sep a b
    have cover : x ∈ F → x ∈ M.A ∨ x ∈ M.B := fun h =>
      mem_union.mp (M.within (.inr (.inr f)) h)
    have joint : x ∈ S ↔ x ∈ F ∧ x ∈ G := mem_inter
    unfold R
    rw [seisFilas]
    unfold grado ind
    split_ifs <;> grind
  have ss : S ⊆ base R := fun x h => en_base (by rw [(deg x).1 h]; omega)
  have per (x : α) (_ : x ∈ base R) : wt R x = if x ∈ S then 4 else 0 := by
    unfold wt
    by_cases h : x ∈ S
    · simp [h,(deg x).1 h]
    · have := (deg x).2 h
      simp [h,show (occ R x).card-3=0 by omega]
  have eq : quad R = S := by
    ext x
    rw [es_quad]
    exact ⟨fun h => Classical.byContradiction fun n => by have := (deg x).2 n; omega,(deg x).1⟩
  change load R = 8*m ∧ (quad R).card=2*m ∧ ∀ x, (occ R x).card ≤ 4
  refine ⟨?_,by rw [eq,sz],?_⟩
  · have filter : (base R).filter (fun x => x ∈ S) = S := by
      ext x
      simp only [mem_filter]
      exact ⟨And.right,fun p => ⟨ss p,p⟩⟩
    unfold load
    rw [sum_congr rfl per,← sum_filter,filter,sum_const,Nat.nsmul_eq_mul,sz]
    omega
  intro x
  by_cases h : x ∈ S
  · exact ((deg x).1 h).le
  exact ((deg x).2 h).trans (by decide)

/-- Fix the reference, the failing six base rows and any selected base
row. The five rows added to the old list are exactly the remaining five. -/
theorem sharp_given (left : M.A ∈ M.trim W) (right : M.B ∈ M.trim W)
    (ref : A=M.A ∨ A=M.B) (size : J.card=6)
    (rows : ∀ E ∈ J, M.Base E ∧ E ∈ M.trim W)
    (bad : ¬ Covered (insert A J)) (chosen : F ∈ J) :
    ∃ R : Lista α, Corta (M.trim W) R ∧ load R=8*m ∧ (quad R).card=2*m ∧
      ∃ i j : Idx, i ≠ j ∧ R i = A ∧ R j = F ∧
        ((J.erase F : Finset (Finset α)) : Set (Finset α)) ⊆ M.trim W ∧
        (J.erase F).card=5 ∧ ¬ Covered (insert (R i) (insert (R j) (J.erase F))) := by
  obtain ⟨bf,f⟩ := rows F chosen
  obtain ⟨G,bg,g,join⟩ := M.complementary_base bf f
  let R := lista M.A M.A M.B M.B F G
  obtain ⟨pay,quads,cap⟩ := M.two_reference_load bf bg join
  have all : ∀ i, R i ∈ M.trim W := by
    intro i
    fin_cases i <;> first | exact left | exact right | exact f | exact g
  have first : ∃ i : Idx, i ≠ 4 ∧ R i = A := by
    rcases ref with rfl|rfl
    · exact ⟨0,by decide,rfl⟩
    exact ⟨2,by decide,rfl⟩
  obtain ⟨i,ne,eq⟩ := first
  have last : R 4 = F := rfl
  refine ⟨R,⟨all,cap⟩,pay,quads,i,4,ne,eq,last,?_,?_,?_⟩
  · exact fun E h => (rows E (mem_of_mem_erase h)).2
  · rw [card_erase_of_mem chosen,size]
  rw [eq,last,insert_erase chosen]
  exact bad

theorem sharp_witness (left : M.A ∈ M.trim W) (right : M.B ∈ M.trim W)
    (ref : A=M.A ∨ A=M.B) (w : M.Witness W A) :
    ∃ R : Lista α, Corta (M.trim W) R ∧ load R=8*m ∧ (quad R).card=2*m ∧
      ∃ i j : Idx, i ≠ j ∧ R i = A ∧ M.Base (R j) ∧
        ∃ L : Finset (Finset α), (L : Set (Finset α)) ⊆ M.trim W ∧ L.card=5 ∧
          ¬ Covered (insert (R i) (insert (R j) L)) := by
  obtain ⟨J,size,rows,_,bad⟩ := w
  obtain ⟨F,chosen⟩ := card_pos.mp (show 0<J.card by omega)
  obtain ⟨R,cap,pay,quads,i,j,ne,first,last,sub,count,no⟩ :=
    M.sharp_given left right ref size rows bad chosen
  exact ⟨R,cap,pay,quads,i,j,ne,first,by rw [last]; exact (rows F chosen).1,
    J.erase F,sub,count,no⟩

/-- Both original references can be retained in separate failures. -/
theorem trim_sharp (good : M.Good W T₀) (ref : A=M.A ∨ A=M.B) :
    ∃ R : Lista α, Corta (M.trim W) R ∧ load R=8*m ∧ (quad R).card=2*m ∧
      ∃ i j : Idx, i ≠ j ∧ R i = A ∧ M.Base (R j) ∧
        ∃ L : Finset (Finset α), (L : Set (Finset α)) ⊆ M.trim W ∧ L.card=5 ∧
          ¬ Covered (insert (R i) (insert (R j) L)) := by
  apply M.sharp_witness good.left good.right ref
  rcases ref with rfl|rfl
  · exact good.oneL
  exact good.oneR

#print axioms complementary_base
#print axioms two_reference_load
#print axioms sharp_given
#print axioms sharp_witness
#print axioms trim_sharp
end PairBarrier.Data
