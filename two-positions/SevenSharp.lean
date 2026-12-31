import SevenWidth

/-!
Sharpness for every positive m. The reference construction is due to Plasma AI.
The present block sizes attain the three-tenths width bound exactly.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura Amplitud
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {R : Lista α}

private theorem split_part7 (V : Finset α) (t : ℕ) (h : t ≤ V.card) :
    ∃ B C, V = B ∪ C ∧ B.card=t ∧ C.card=V.card-t := by
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq h
  exact ⟨B,V \ B,(union_sdiff_of_subset hb).symm,cb,
    by rw [card_sdiff_of_subset hb,cb]⟩

private theorem masks7 :
    ∃ V : Lista α, (∀ i, (V i).card ≤ 8*m) ∧
      (∀ F, Disjoint F (V 0) → (M.X ∩ F).card ≤ 3*m) ∧
      (∀ G, Disjoint G (V 1) → (M.Y ∩ G).card ≤ 4*m) ∧
      ∀ x ∈ M.X, ∀ y ∈ M.U, ∃ i, x ∈ V i ∧ y ∈ V i := by
  obtain ⟨P,Q₁,ex,cp,cq₁⟩ := split_part7 M.X (3*m) (by rw [M.cx]; omega)
  rw [M.cx] at cq₁
  obtain ⟨Q,R,eq,cq,cr⟩ := split_part7 Q₁ (3*m) (by omega)
  obtain ⟨S,T,ey,cs,ct⟩ := split_part7 M.Y (4*m) (by rw [M.cy]; omega)
  rw [M.cy] at ct
  obtain ⟨V,W,ev,cv,cw⟩ := split_part7 S (2*m) (by omega)
  obtain ⟨U,Z,et,cu,cz⟩ := split_part7 T (2*m) (by omega)
  let L : Lista α := lista (Q ∪ R ∪ U) (P ∪ U ∪ Z) (P ∪ Q ∪ V)
    (P ∪ R ∪ W) (Q ∪ W ∪ Z) (R ∪ V ∪ Z)
  have size (i : Idx) : (L i).card ≤ 8*m := by
    fin_cases i <;> apply (tresCard _ _ _).trans <;> omega
  refine ⟨L,size,?_,?_,?_⟩
  · intro F d
    have low : (M.X ∩ F) ⊆ P := by
      intro x h
      obtain ⟨hx,hf⟩ := mem_inter.mp h
      have n : x ∉ Q ∪ R ∪ U := disjoint_left.mp d hf
      rw [ex,eq] at hx
      simp only [mem_union] at hx n
      tauto
    exact (card_le_card low).trans cp.le
  · intro G d
    have low : (M.Y ∩ G) ⊆ S := by
      intro y h
      obtain ⟨hy,hg⟩ := mem_inter.mp h
      have n : y ∉ P ∪ U ∪ Z := disjoint_left.mp d hg
      rw [ey,et] at hy
      simp only [mem_union] at hy n
      tauto
    exact (card_le_card low).trans cs.le
  intro x hx y hy
  rw [ex,eq] at hx
  rw [Data.U,ex,eq,ey,ev,et] at hy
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
private theorem replace7 {S : Finset α} (pos : S.Nonempty) (x : α)
    (condition : x ∈ M.U → x ∈ S) :
    ∃ z ∈ S, ∀ C, M.Base C → x ∈ C → z ∈ C := by
  by_cases h : x ∈ M.U
  · exact ⟨x,condition h,fun _ _ p => p⟩
  obtain ⟨z,p⟩ := pos
  exact ⟨z,p,fun _ c u => (h (c.1 u)).elim⟩

theorem width_both_A :
    ∃ J : Finset (Finset α), J.card=6 ∧ (∀ G ∈ J, M.Base G) ∧
      (insert M.A J).card=7 ∧ ¬ Covered (insert M.A J) ∧
      (∃ F∈J, (M.X ∩ F).card = 3*m ∧ (M.Y ∩ F).card = 7*m) ∧
      (∃ G∈J, (M.X ∩ G).card = 6*m ∧ (M.Y ∩ G).card = 4*m) := by
  obtain ⟨V,small,width,opp,mask⟩ := M.masks7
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
      obtain ⟨u',ux,transfer⟩ := M.replace7 xp u (by
        intro h
        have := mem_inter.mpr (show u ∈ M.U ∧ u ∈ M.A from ⟨h,a⟩)
        rwa [M.au] at this)
      obtain ⟨v',vu,transfer'⟩ := M.replace7 up v (fun h => h)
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
  have sixJ : J.card=6 := by omega
  have inJ (i : Idx) : C i ∈ J := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have bounds (i : Idx) :
      3*m ≤ (M.X ∩ C i).card ∧ 4*m ≤ (M.Y ∩ C i).card ∧
        (M.X ∩ C i).card + (M.Y ∩ C i).card = 10*m := by
    let L := J.erase (C i)
    have sizeL : L.card=5 := by rw [show L=J.erase (C i) from rfl,card_erase_of_mem (inJ i),sixJ]
    have subL : (L : Set (Finset α)) ⊆ M.family :=
      fun G g => Or.inr (Or.inr (all G (mem_erase.mp g).2))
    have eq : insert (C i) L = J := insert_erase (inJ i)
    have low := M.width_range_A (base i) subL sizeL.le (by rw [eq]; exact no)
    refine ⟨low.1,low.2.2.1,?_⟩
    have d : Disjoint (M.X ∩ C i) (M.Y ∩ C i) :=
      (M.xy.mono_left inter_subset_left).mono_right inter_subset_left
    rw [← card_union_of_disjoint d,← union_inter_distrib_right]
    exact (congrArg card (inter_eq_right.mpr (base i).1)).trans (base i).2
  have := width (C 0) (dis 0)
  have := opp (C 1) (dis 1)
  have := bounds 0
  have := bounds 1
  exact ⟨J,sixJ,all,by omega,no,⟨C 0,inJ 0,by omega,by omega⟩,
    ⟨C 1,inJ 1,by omega,by omega⟩⟩

theorem width_both_B :
    ∃ J : Finset (Finset α), J.card=6 ∧ (∀ G ∈ J, M.Base G) ∧
      (insert M.B J).card=7 ∧ ¬ Covered (insert M.B J) ∧
      (∃ F∈J, (M.Y ∩ F).card = 3*m ∧ (M.X ∩ F).card = 7*m) ∧
      (∃ G∈J, (M.Y ∩ G).card = 6*m ∧ (M.X ∩ G).card = 4*m) := by
  simpa only [swap_base,swap_A,show M.swap.X=M.Y from rfl,show M.swap.Y=M.X from rfl]
    using M.swap.width_both_A

#print axioms width_both_A
#print axioms width_both_B
theorem width_sharp_A :
    ∃ F, M.Base F ∧ (M.X ∩ F).card = 3*m ∧ (M.Y ∩ F).card = 7*m ∧
      ∃ L : Finset (Finset α), L.card = 5 ∧ (∀ G ∈ L, M.Base G) ∧
        (insert M.A (insert F L)).card = 7 ∧ ¬ Covered (insert M.A (insert F L)) := by
  obtain ⟨J,cj,all,sz,no,⟨F,f,xf,yf⟩,_⟩ := M.width_both_A
  refine ⟨F,all F f,xf,yf,J.erase F,?_,fun G g => all G (mem_erase.mp g).2,?_⟩
  · rw [card_erase_of_mem f,cj]
  rw [insert_erase f]
  exact ⟨sz,no⟩

theorem width_sharp_B :
    ∃ F, M.Base F ∧ (M.Y ∩ F).card = 3*m ∧ (M.X ∩ F).card = 7*m ∧
      ∃ L : Finset (Finset α), L.card = 5 ∧ (∀ G ∈ L, M.Base G) ∧
        (insert M.B (insert F L)).card = 7 ∧ ¬ Covered (insert M.B (insert F L)) := by
  simpa only [swap_base,swap_A,show M.swap.X=M.Y from rfl,show M.swap.Y=M.X from rfl] using M.swap.width_sharp_A

#print axioms width_sharp_A
#print axioms width_sharp_B
end PairBarrier.Data
