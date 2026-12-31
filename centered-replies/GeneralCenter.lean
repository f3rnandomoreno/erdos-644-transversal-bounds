import TripleCharge

/-!
Select a row F by using a provisional support. A second choice of the
support then centres F for the first query of the four-star argument.
Both choices are genuine replies. No seven-row assumption is used here.
Research directed by Fernando Moreno Ruiz.
-/
namespace GeneralCenter
open Finset Cobertura Seis Amplitud
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C P F G K : Finset α} {k T e s a c : ℕ} {R : Lista α}

/-- A veto in the double points gives an anchored support.
The number of uncovered slots in the exposed part is c. -/
theorem support (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (mn : Minima H R) (qt : (quad R).card ≤ T)
    (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H) (ek : K = A ∩ B ∩ C) (empty : Disjoint K G)
    (ep : P = TripleCharge.doubles A B C)
    (count : P.card=T+s) (balance : k+s+K.card=T+(quad R).card+e)
    (small : T+e<k)
    (hg : G ∈ H) (pg : (P ∩ G).card ≤ s) :
    ∃ a c : ℕ, a+c=e ∧ (P ∩ G).card+c=s ∧ (P ∪ G).card=k+T+c ∧
      ∀ J ∈ H, (J \ (P ∪ G)).card ≤ a := by
  have less : K.card+(P ∩ G).card < (quad R).card := by omega
  have pay := fun J hj => TripleCharge.test hr mn qt ha hb hc hg (F:=J) hj ek empty ep less
  have use := pay G hg
  have lim : ((P ∪ G) ∩ G).card ≤ G.card := card_le_card inter_subset_right
  have kg := un _ hg
  have tot := card_union_add_card_inter P G
  let c := s-(P ∩ G).card
  refine ⟨e-c,c,by unfold c; omega,by unfold c; omega,by unfold c; omega,?_⟩
  intro J hj
  have price := pay J hj
  have val := card_sdiff_add_card_inter J (P ∪ G)
  rw [inter_comm,un _ hj] at val
  unfold c
  omega

/-- Split the veto between P and the exclusive part of the provisional
row. The required intermediate interval has length s. -/
theorem intermediate (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (count : P.card=T+s)
    (base : e≤s) (small : T+e<k)
    (hg : G ∈ H) (ac : a+c=e) (gc : (P ∩ G).card+c=s)
    (escape : ∀ J ∈ H, (J \ (P ∪ G)).card ≤ a) :
    ∃ F ∈ H, (F \ P).card ≤ k/2 ∧ k/2 ≤ (F \ P).card+s := by
  let z := k-k/2+e-s
  have kg := un _ hg
  have full := card_sdiff_add_card_inter G P
  rw [inter_comm G P] at full
  have enough : z ≤ (G \ P).card := by unfold z; omega
  obtain ⟨Z,zz,cz⟩ := exists_subset_card_eq enough
  obtain ⟨W,wp,cw⟩ := exists_subset_card_eq (s:=P) (n:=T-z) (by omega)
  obtain ⟨F,hf,miss⟩ := hr (Z ∪ W) (by
    have := card_union_le Z W
    unfold z at *
    omega)
  obtain ⟨fz,fw⟩ := disjoint_union_right.mp miss
  have out := escape F hf
  have sub : F \ P ⊆ ((G \ P) \ Z) ∪ (F \ (P ∪ G)) := by
    intro x h
    obtain ⟨xf,np⟩ := mem_sdiff.mp h
    by_cases g : x∈G
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨g,np⟩,disjoint_left.mp fz xf⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨xf,fun q => (mem_union.mp q).elim np g⟩)
  have lim := (card_le_card sub).trans (card_union_le _ _)
  rw [card_sdiff_of_subset zz] at lim
  have sum := card_sdiff_add_card_inter F P
  have incl : F ∩ P ⊆ P \ W := fun _ h =>
    mem_sdiff.mpr ⟨(mem_inter.mp h).2,disjoint_left.mp fw (mem_inter.mp h).1⟩
  have low := card_le_card incl
  rw [card_sdiff_of_subset wp] at low
  have kf := un _ hf
  unfold z at *
  exact ⟨F,hf,by omega,by omega⟩

/-- Prescribe exactly how many points of F can be exposed in P. -/
theorem expose (kd : K.card+T ≤ k) (kp : K ⊆ P) (hr : Resiste H (T+1)) (rank : 3*k ≤ 4*T)
    (count : P.card=T+s) (kf : F.card=k)
    (lo : (F \ P).card ≤ k/2) (hi : k/2 ≤ (F \ P).card+s) :
    ∃ G ∈ H, Disjoint K G ∧ (P ∩ G).card ≤ s ∧
      (F ∩ (P ∩ G)).card + (F \ P).card ≤ k/2 ∧
      k/2 + (P ∩ G).card ≤ (F ∩ (P ∩ G)).card + (F \ P).card + s := by
  let n := k/2-(F \ P).card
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

theorem main (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (_tk : T ≤ k) (mn : Minima H R)
    (qt : (quad R).card ≤ 3*(k-T)) (large : k+K.card ≤ (quad R).card+T)
    (small : T+e<k) (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H)
    (ek : K = A ∩ B ∩ C) (kd : K.card+T ≤ k)
    (eq : (A ∪ B ∪ C).card + e + 2*T + (quad R).card = 4*k) :
    ∃ G ∈ H, ∃ Y : Finset α, G ⊆ Y ∧ ∃ a c : ℕ, a+c=e ∧ Y.card=k+T+c ∧
      (∀ J ∈ H, (J \ Y).card ≤ a) ∧ ∃ F∈H,
      k+(F \ Y).card ≤ 2*(G \ F).card+1 ∧
      2*(G \ F).card ≤ k+(F \ Y).card+a+2*c+1 := by
  let P := TripleCharge.doubles A B C
  let s := P.card-T
  have count : P.card+(A ∪ B ∪ C).card+K.card=3*k :=
    TripleCharge.mass (un _ ha) (un _ hb) (un _ hc) ek
  have full : P.card=T+s := by unfold s; omega
  have balance : k+s+K.card=T+(quad R).card+e := by omega
  have sup (G : Finset α) (hg : G∈H) (away : Disjoint K G) (pg : (P ∩ G).card ≤ s) := support hr un mn (by omega) ha hb hc ek away (P:=P) rfl full balance small hg pg
  have kp : K ⊆ P := by
    rw [ek]
    exact inter_subset_left.trans subset_union_left
  obtain ⟨G₀,hg₀,q₀,kg₀⟩ := prioridad hr kp
  have away₀ : Disjoint K G₀ :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  obtain ⟨a₀,c₀,ac₀,gc₀,_,escape₀⟩ := sup G₀ hg₀ away₀ (by omega)
  obtain ⟨F,hf,lo,hi⟩ :=
    intermediate hr un rank full (by omega) small hg₀ ac₀ gc₀ escape₀
  obtain ⟨G,hg,away,pg,pay,discount⟩ := expose kd kp hr rank full (un _ hf) lo hi
  obtain ⟨a,c,ac,gc,cy,escape⟩ := sup G hg away pg
  refine ⟨G,hg,P ∪ G,subset_union_right,a,c,ac,cy,escape,F,hf,?_⟩
  have extra := escape F hf
  have pa := card_sdiff_add_card_inter F P
  have ga := card_sdiff_add_card_inter G F
  have fa := card_sdiff_add_card_inter F G
  have left := card_sdiff_add_card_inter (F \ G) P
  have diff : (F \ G) \ P = F \ (P ∪ G) := by
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  have count' := card_sdiff_add_card_inter (F ∩ P) G
  have id : (F \ G) ∩ P = (F ∩ P) \ G := by
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [diff,id] at left
  rw [inter_assoc] at count'
  rw [inter_comm G F] at ga
  have kf := un _ hf
  have kg := un _ hg
  constructor <;> omega

#print axioms support
#print axioms intermediate
#print axioms expose
#print axioms main
end GeneralCenter
