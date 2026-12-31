import SharpSlope

/-!
A biased split on the first support. The second support is chosen
only for the lower end of the resulting range.
Research directed by Fernando Moreno Ruiz.
-/
namespace ShiftedChoice
open Finset Cobertura Seis Amplitud
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C P F G K : Finset α} {k T e s a c u : ℕ} {R : Lista α}

/-- Prescribe exactly how many points of F can be exposed in P. -/
theorem expose (kp : K ⊆ P) (hr : Resiste H (T+1)) (low : k+K.card ≤ T+u) (high : u+K.card ≤ k)
    (count : P.card=T+s) (kf : F.card=k)
    (lo : (F \ P).card ≤ u) (hi : u ≤ (F \ P).card+s) :
    ∃ G ∈ H, Disjoint K G ∧ (P ∩ G).card ≤ s ∧
      (F ∩ (P ∩ G)).card + (F \ P).card ≤ u ∧
      u + (P ∩ G).card ≤ (F ∩ (P ∩ G)).card + (F \ P).card + s := by
  let n := u-(F \ P).card
  have f := card_sdiff_add_card_inter F P
  have p := card_sdiff_add_card_inter P F
  rw [inter_comm P F] at p
  have vc (U : Finset α) : U.card ≤ (U \ K).card+K.card :=
    calc U.card = (U \ K).card + (U ∩ K).card := (card_sdiff_add_card_inter U K).symm
         _ ≤ _ := Nat.add_le_add_left (card_le_card inter_subset_right) _
  obtain ⟨I,iv',ci⟩ := exists_subset_card_eq (s:=(F ∩ P) \ K) (n:=n)
    (by have := vc (F ∩ P); unfold n; omega)
  obtain ⟨J,jv',cj⟩ := exists_subset_card_eq (s:=(P \ F) \ K) (n:=s-n)
    (by have := vc (P \ F); unfold n; omega)
  have iv : I ⊆ F ∩ P := iv'.trans sdiff_subset
  have jv : J ⊆ P \ F := jv'.trans sdiff_subset
  have dis : Disjoint I J :=
    (sdiff_disjoint.mono_right (iv.trans inter_subset_left)).symm.mono_right jv
  have sub : I ∪ J ⊆ P := union_subset (iv.trans inter_subset_right) (jv.trans sdiff_subset)
  have total : (I ∪ J).card=s := by
    rw [card_union_of_disjoint dis]
    unfold n at *
    omega
  obtain ⟨G,hg,miss⟩ := hr (P \ (I ∪ J)) (by rw [card_sdiff_of_subset sub]; omega)
  have away : Disjoint K G := by
    refine disjoint_left.mpr fun x xk xg => disjoint_left.mp miss xg ?_
    exact mem_sdiff.mpr ⟨kp xk,fun h => (mem_union.mp h).elim
      (fun hi => (mem_sdiff.mp (iv' hi)).2 xk) (fun hj => (mem_sdiff.mp (jv' hj)).2 xk)⟩
  have exposed : P ∩ G ⊆ I ∪ J := by
    intro x h
    exact Classical.byContradiction fun no =>
      disjoint_left.mp miss (mem_inter.mp h).2 (mem_sdiff.mpr ⟨(mem_inter.mp h).1,no⟩)
  have part : F ∩ (P ∩ G) ⊆ I := by
    intro x h
    obtain ⟨xf,pg⟩ := mem_inter.mp h
    exact (mem_union.mp (exposed pg)).resolve_right (fun v => (mem_sdiff.mp (jv v)).2 xf)
  have rest : (P ∩ G) \ F ⊆ J := by
    intro x h
    obtain ⟨pg,nf⟩ := mem_sdiff.mp h
    exact (mem_union.mp (exposed pg)).resolve_left (fun v => nf (mem_inter.mp (iv v)).1)
  have sum := card_sdiff_add_card_inter (P ∩ G) F
  rw [inter_comm (P ∩ G) F] at sum
  have i := card_le_card part
  have j := card_le_card rest
  unfold n at *
  exact ⟨G,hg,away,(card_le_card exposed).trans total.le,by omega,by omega⟩

/-- Include the entire overlap with G in the first veto. -/
theorem split (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (count : P.card=T+s) (hg : G ∈ H)
    (low : k+(P ∩ G).card ≤ T+u) (high : u ≤ k) (enough : (P ∩ G).card ≤ u) :
    ∃ F ∈ H, u ≤ (F \ P).card+s ∧
        (F ∩ G).card + (P ∩ G).card ≤ u ∧ Disjoint F (P ∩ G) := by
  have kg := un _ hg
  have sum := card_sdiff_add_card_inter G P
  rw [inter_comm G P] at sum
  obtain ⟨Z,z,cz⟩ := exists_subset_card_eq (s:=G \ P) (n:=k-u) (by omega)
  obtain ⟨W,gw,wp,cw⟩ := exists_subsuperset_card_eq
    (show P ∩ G ⊆ P from inter_subset_left) (n:=T-(k-u)) (by omega) (by omega)
  obtain ⟨F,hf,d⟩ := hr (Z ∪ W) (by have := card_union_le Z W; omega)
  obtain ⟨fz,fw⟩ := disjoint_union_right.mp d
  have fg : Disjoint F (P ∩ G) := fw.mono_right gw
  have incl : F ∩ P ⊆ P \ W := fun _ h =>
    mem_sdiff.mpr ⟨(mem_inter.mp h).2,disjoint_left.mp fw (mem_inter.mp h).1⟩
  have left := card_le_card incl
  rw [card_sdiff_of_subset wp] at left
  have right : F ∩ G ⊆ (G \ P) \ Z := by
    intro x h
    obtain ⟨xf,xg⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xg,fun xp =>
      disjoint_left.mp fg xf (mem_inter.mpr ⟨xp,xg⟩)⟩,disjoint_left.mp fz xf⟩
  have cap := card_le_card right
  rw [card_sdiff_of_subset z] at cap
  have hf' := un _ hf
  have rest := card_sdiff_add_card_inter F P
  exact ⟨F,hf,by omega,by omega,fg⟩

#print axioms expose
#print axioms split
end ShiftedChoice
