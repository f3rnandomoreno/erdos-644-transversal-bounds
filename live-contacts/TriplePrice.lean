import LiveCuts

/-!
A vertex-cover inequality for four prescribed rows, and its exact
specialization to a triple against a fixed row. The half-row argument
adapts the residual-family argument in Plasma AI, Six row exchanges,
to any set meeting every covering pair. See paper.pdf for attribution.
Research directed by Fernando Moreno Ruiz.
-/
namespace TriplePrice
open Finset Cobertura CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {H P : Set (Finset α)}
variable {D F G J U Z X Y : Finset α} {K : Frame α} {k T t j : ℕ}

/-- A vertex cover of the graph of covering pairs has a price,
even if the four rows have nonempty common intersection. -/
theorem vertex (hp : P7 H) (hr : Resiste H (T+1))
    (rank : ∀ F ∈ H, F.card ≤ k) (rows : K.In H) (block : Blocks K Z) :
    T+1 ≤ Z.card+(k+1)/2 := by
  by_contra! bad
  obtain ⟨F,f,fd⟩ := hr Z (by omega)
  have size := rank _ f
  obtain ⟨L,lf,cl⟩ := exists_subset_card_eq (s := F) (n := F.card/2) (by omega)
  have rest := card_sdiff_add_card_eq_card lf
  obtain ⟨G,g,gd⟩ := hr (Z ∪ L) (by have := card_union_le Z L; omega)
  obtain ⟨J,c,jd⟩ := hr (Z ∪ (F \ L)) (by have := card_union_le Z (F \ L); omega)
  obtain ⟨gz,gl⟩ := disjoint_union_right.mp gd
  obtain ⟨jz,jl⟩ := disjoint_union_right.mp jd
  have fail {x y : α} (xz : x ∈ Z)
      (af : x ∈ F ∨ y ∈ F) (ag : x ∈ G ∨ y ∈ G) (aj : x ∈ J ∨ y ∈ J) : False := by
    have yf := af.resolve_left (fun e => disjoint_left.mp fd e xz)
    have yg := ag.resolve_left (fun e => disjoint_left.mp gz e xz)
    have yj := aj.resolve_left (fun e => disjoint_left.mp jz e xz)
    exact disjoint_left.mp jl yj (mem_sdiff.mpr ⟨yf,disjoint_left.mp gl yg⟩)
  obtain ⟨x,y,cov,hf,hg,hj⟩ := FocusBridge.seven hp rows f g c
  rcases block x y cov with xz|yz
  · exact fail xz hf hg hj
  · exact fail yz hf.symm hg.symm hj.symm

/-- The distinguished endpoint either lies in D and a second row,
or its partner is common to the other three rows. -/
theorem star (D F G J : Finset α) :
    Blocks (⟨F,G,J,D⟩ : Frame α)
      ((D ∩ (F ∪ G ∪ J)) ∪ ((F ∩ G ∩ J) \ D)) := by
  intro x y cov
  simp only [Frame.covers] at cov
  simp only [mem_union,mem_inter,mem_sdiff]
  grind

/-- No uniformity, positivity or six-row minimum is needed here. -/
theorem triple (hp : P7 H) (hr : Resiste H (T+1))
    (rank : ∀ F ∈ H, F.card ≤ k) (d : D ∈ H) (f : F ∈ H) (g : G ∈ H) (c : J ∈ H) :
    T+1 ≤ (D ∩ (F ∪ G ∪ J)).card + ((F ∩ G ∩ J) \ D).card + (k+1)/2 := by
  have price := vertex hp hr rank (K := ⟨F,G,J,D⟩) ⟨f,g,c,d⟩ (star D F G J)
  have pair : Disjoint (D ∩ (F ∪ G ∪ J)) ((F ∩ G ∩ J) \ D) :=
    sdiff_disjoint.symm.mono_left inter_subset_left
  rwa [card_union_of_disjoint pair] at price

/-- The projected family on the complement of D. Only U within D
is left free. Repetitions, including three identical rows, are allowed. -/
def outside (H : Set (Finset α)) (D U : Finset α) :=
  Proj H (D \ U) (fun F => F \ D)

def Thick (P : Set (Finset α)) (t : ℕ) : Prop :=
  ∀ X ∈ P, ∀ Y ∈ P, ∀ Z ∈ P, t+1 ≤ (X ∩ Y ∩ Z).card

/-- One step converts a lower bound on triple intersections into a
lower bound on pair intersections, using the actual avoidance budget. -/
theorem Thick.pair (common : Thick P t) (res : Resiste P (j+1))
    (x : X ∈ P) (y : Y ∈ P) : t+j+1 ≤ (X ∩ Y).card := by
  obtain ⟨L,sub,cl⟩ := exists_subset_card_eq (s := X ∩ Y)
    (n := min j (X ∩ Y).card) (min_le_right _ _)
  obtain ⟨Z,z,dis⟩ := res L (by omega)
  have size := common X x Y y Z z
  have cut := Amplitud.recorte sub dis
  omega

theorem Thick.one (common : Thick P t) (res : Resiste P (j+1))
    (x : X ∈ P) : t+2*j+1 ≤ X.card := by
  obtain ⟨L,sub,cl⟩ := exists_subset_card_eq (s := X)
    (n := min j X.card) (min_le_right _ _)
  obtain ⟨Y,y,dis⟩ := res L (by omega)
  have size := common.pair res x y
  have cut := Amplitud.recorte sub dis
  omega

theorem Thick.support (common : Thick P t) (res : Resiste P (j+1))
    (sub : ∀ X ∈ P, X ⊆ U) : t+3*j+1 ≤ U.card := by
  obtain ⟨L,lu,cl⟩ := exists_subset_card_eq (s := U)
    (n := min j U.card) (min_le_right _ _)
  obtain ⟨X,x,dis⟩ := res L (by omega)
  have size := common.one res x
  have inc : X ⊆ U \ L := fun _ h => mem_sdiff.mpr ⟨sub X x h,disjoint_left.mp dis h⟩
  have n := card_le_card inc
  rw [card_sdiff_of_subset lu] at n
  omega

/-- Every window U of d+j points in D works simultaneously.
The same estimates hold on an infinite ground set. -/
theorem window (hp : P7 H) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (margin : 3*k ≤ 4*T) (tk : T ≤ k)
    (d : D ∈ H) (ud : U ⊆ D) (cu : U.card = k-T+j) (jr : j ≤ (4*T-3*k)/2) :
    let b := (4*T-3*k)/2
    let P := outside H D U
    P.Nonempty ∧ Resiste P (j+1) ∧ (∃ p, Number P p ∧ j < p) ∧
    Thick P (b-j) ∧
    (∀ X ∈ P, ∀ Y ∈ P, b+1 ≤ (X ∩ Y).card) ∧
    (∀ X ∈ P, b+j+1 ≤ X.card) ∧
    (∀ S : Finset α, (∀ X ∈ P, X ⊆ S) → b+2*j+1 ≤ S.card) := by
  intro b P
  change j ≤ b at jr
  have kd := un D d
  have dec := card_sdiff_add_card_eq_card ud
  have budget : Resiste P (j+1) := by
    intro W size
    obtain ⟨F,f,fw⟩ := hr ((D \ U) ∪ W) (by have := card_union_le (D \ U) W; omega)
    obtain ⟨fd,sep⟩ := disjoint_union_right.mp fw
    exact ⟨F \ D,⟨F,f,fd,rfl⟩,sep.mono_left sdiff_subset⟩
  have common : Thick P (b-j) := by
    rintro _ ⟨F,f,fd,rfl⟩ _ ⟨G,g,gd,rfl⟩ _ ⟨J,c,jd,rfl⟩
    have cost := triple hp hr (fun E e => (un E e).le) d f g c
    have incl : D ∩ (F ∪ G ∪ J) ⊆ U := by
      intro x hx
      obtain ⟨xd,inside⟩ := mem_inter.mp hx
      by_contra no
      have outsideU := mem_sdiff.mpr ⟨xd,no⟩
      rcases mem_union.mp inside with fg|xj
      · rcases mem_union.mp fg with xf|xg
        · exact disjoint_left.mp fd xf outsideU
        · exact disjoint_left.mp gd xg outsideU
      · exact disjoint_left.mp jd xj outsideU
    have sub := card_le_card incl
    have eq : (F \ D) ∩ (G \ D) ∩ (J \ D) = (F ∩ G ∩ J) \ D := by
      ext x
      simp only [mem_sdiff,mem_inter]
      grind
    rw [eq]
    unfold b at *
    omega
  have three : Cross P P P := by
    intro X x Y y Z z
    have cnt := common X x Y y Z z
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (X ∩ Y ∩ Z).card by omega)
    obtain ⟨xy,vz⟩ := mem_inter.mp hv
    exact ⟨v,(mem_inter.mp xy).1,(mem_inter.mp xy).2,vz⟩
  obtain ⟨R,r,_⟩ := budget ∅ (by simp)
  have non : P.Nonempty := ⟨R,r⟩
  obtain ⟨p,hp'⟩ := three.number non non
  obtain ⟨V,cv,hv⟩ := hp'.2
  have psize := lower_of_hits budget hv
  refine ⟨non,budget,⟨p,hp',by omega⟩,common,?_,?_,?_⟩
  · intro X x Y y
    have := common.pair budget x y
    omega
  · intro X x
    have := common.one budget x
    omega
  · intro S inc
    have := common.support budget inc
    omega

/-- An explicit outside intersection bound on actual replies. -/
theorem replies (hp : P7 H) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (margin : 3*k ≤ 4*T) (tk : T ≤ k)
    (d : D ∈ H) (ud : U ⊆ D) (cu : U.card = k-T+j) (jr : j ≤ (4*T-3*k)/2)
    (f : F ∈ H) (fd : Disjoint F (D \ U)) (g : G ∈ H) (gd : Disjoint G (D \ U))
    (c : J ∈ H) (jd : Disjoint J (D \ U)) :
    let b := (4*T-3*k)/2
    b-j+1 ≤ ((F ∩ G ∩ J) \ D).card ∧
    b+1 ≤ ((F ∩ G) \ D).card ∧
    b+j+1 ≤ (F \ D).card := by
  obtain ⟨_,_,_,common,pair,one,_⟩ := window hp hr un margin tk d ud cu jr
  have r : F \ D ∈ outside H D U := ⟨F,f,fd,rfl⟩
  have s : G \ D ∈ outside H D U := ⟨G,g,gd,rfl⟩
  have v : J \ D ∈ outside H D U := ⟨J,c,jd,rfl⟩
  have three := common _ r _ s _ v
  have two := pair _ r _ s
  have et : (F \ D) ∩ (G \ D) ∩ (J \ D) = (F ∩ G ∩ J) \ D := by
    ext x
    simp only [mem_sdiff,mem_inter]
    grind
  have ep : (F \ D) ∩ (G \ D) = (F ∩ G) \ D := by
    ext x
    simp only [mem_sdiff,mem_inter]
    grind
  rw [et] at three
  rw [ep] at two
  exact ⟨three,two,one _ r⟩


/-- Any two replies yield a transversal even after deleting an arbitrary
set of at most b-j exterior points. There is no assumption on R. -/
theorem trimmed_transversal (hp : P7 H) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (margin : 3*k ≤ 4*T) (tk : T ≤ k)
    (d : D ∈ H) (ud : U ⊆ D) (cu : U.card = k-T+j) (jr : j ≤ (4*T-3*k)/2)
    (f : F ∈ H) (fd : Disjoint F (D \ U)) (g : G ∈ H) (gd : Disjoint G (D \ U))
    (R : Finset α) (small : R.card ≤ (4*T-3*k)/2-j) :
    Hits H ((D \ U) ∪ (((F ∩ G) \ D) \ R)) := by
  intro J c
  by_contra miss
  have jd : Disjoint J (D \ U) := disjoint_left.mpr fun x xj xd =>
    miss ⟨x,mem_inter.mpr ⟨xj,mem_union_left _ xd⟩⟩
  have n := (replies hp hr un margin tk d ud cu jr f fd g gd c jd).1
  have sub : (F ∩ G ∩ J) \ D ⊆ R := by
    intro x h
    obtain ⟨xfgj,nd⟩ := mem_sdiff.mp h
    obtain ⟨xfg,xj⟩ := mem_inter.mp xfgj
    by_contra nr
    exact miss ⟨x,mem_inter.mpr ⟨xj,mem_union_right _
      (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xfg,nd⟩,nr⟩)⟩⟩
  have le := card_le_card sub
  omega

#print axioms vertex
#print axioms star
#print axioms triple
#print axioms Thick.pair
#print axioms Thick.one
#print axioms Thick.support
#print axioms window
#print axioms replies
#print axioms trimmed_transversal
end TriplePrice
