import SplitVetos
import SpreadBridge

/-!
Extra live payment from two independently chosen response classes.
Their additional vetoes together cover T+b points of the fourth row.
Fernando Moreno Ruiz, project lead.
-/

namespace LiveGain
open Finset Cobertura Seis CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D F G L Z U V : Finset α} {K : Frame α} {R : Lista α}
variable {k T q ρ b : ℕ}

/-- The interface required after choosing the four rows. -/
structure Ready (H : Set (Finset α)) (K : Frame α) (k T q : ℕ) : Prop where
  joint : SpreadBridge.Joint H K k T
  cap : (K.a ∩ K.b).card ≤ k/2
  small : (K.a ∩ K.b).card < q
  alive : K.a ∪ K.b ⊆ live K

/-- Two intersections inside the balanced half force a point common to
A,C,D. The large overlap of B,C away from A forces a point common to B,C,D.
Thus every point in A or B has a partner among the four rows. -/
theorem ready (un : ∀ F ∈ H, F.card=k) (margin : 3*k+2 ≤ 4*T)
    (j : SpreadBridge.Joint H K k T)
    (far : (K.a ∩ K.d).card + T ≤ k)
    (upper : (FocusBridge.base K ∪ K.d).card ≤ k+T+ρ)
    (la : L ⊆ K.a) (cl : L.card=(k+1)/2) (il : K.a ∩ K.d ⊆ L)
    (bl : Disjoint K.b L) (cr : Disjoint K.c (K.a \ L))
    (room : 2*ρ + k%2 < k-T) (large : k/2 < q) :
    Ready H K k T q := by
  obtain ⟨a,b,c,d⟩ := j.1
  have empty : K.a ∩ K.b ∩ K.c = ∅ := j.2.1
  have miss := j.2.2.2.1
  have ka := un _ a
  have kb := un _ b
  have kc := un _ c
  have kd := un _ d
  have split := card_sdiff_add_card K.d (FocusBridge.base K)
  rw [union_comm K.d] at split
  have ac : K.a ∪ K.c ⊆ FocusBridge.base K :=
    union_subset_union subset_union_left (Subset.refl _)
  have bc : K.b ∪ K.c ⊆ FocusBridge.base K :=
    union_subset_union subset_union_right (Subset.refl _)
  have ac_size := card_le_card ac
  have bc_size := card_le_card bc
  have ac_both := card_union_add_card_inter K.a K.c
  have bc_both := card_union_add_card_inter K.b K.c
  have ad := card_union_add_card_inter K.a K.d
  have sub : K.a ∪ K.d ⊆ FocusBridge.base K ∪ K.d :=
    union_subset_union (subset_union_left.trans subset_union_left) (Subset.refl _)
  have ext := card_sdiff_add_card_eq_card sub
  have cut : (K.b ∩ K.c) \ K.d ⊆ (FocusBridge.base K ∪ K.d) \ (K.a ∪ K.d) := by
    intro x hx
    obtain ⟨xi,nd⟩ := mem_sdiff.mp hx
    obtain ⟨xb,xc⟩ := mem_inter.mp xi
    have na : x ∉ K.a := by
      intro xa
      have xx : x ∈ K.a ∩ K.b ∩ K.c := mem_inter.mpr ⟨mem_inter.mpr ⟨xa,xb⟩,xc⟩
      rw [empty] at xx
      exact notMem_empty _ xx
    exact mem_sdiff.mpr ⟨mem_union_left _ (bc (mem_union_right _ xc)),by simp [na,nd]⟩
  have cheap := card_le_card cut
  have cost := card_sdiff_add_card_inter (K.b ∩ K.c) K.d
  have yes : (K.b ∩ K.c ∩ K.d).Nonempty := card_pos.mp (by omega)
  obtain ⟨y,hy⟩ := yes
  obtain ⟨ybc,yd⟩ := mem_inter.mp hy
  obtain ⟨yb,yc⟩ := mem_inter.mp ybc
  have ib : K.a ∩ K.c ⊆ L := by
    intro x hx
    obtain ⟨xa,xc⟩ := mem_inter.mp hx
    by_contra no
    exact disjoint_left.mp cr xc (mem_sdiff.mpr ⟨xa,no⟩)
  have room' := card_le_card (union_subset il ib)
  have both := card_union_add_card_inter (K.a ∩ K.d) (K.a ∩ K.c)
  have halves : (k+1)/2 = k/2 + k%2 := by omega
  have lowi : k ≤ (K.a ∩ K.d).card + ρ + T := by omega
  have lowc : k/2 ≤ (K.a ∩ K.c).card + ρ := by omega
  have yes' : ((K.a ∩ K.d) ∩ (K.a ∩ K.c)).Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hz⟩ := yes'
  obtain ⟨zad,zac⟩ := mem_inter.mp hz
  obtain ⟨za,zd⟩ := mem_inter.mp zad
  have zc := (mem_inter.mp zac).2
  have lim : K.a ∩ K.b ⊆ K.a \ L := by
    intro x hx
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨xa,disjoint_left.mp bl xb⟩
  have count := card_le_card lim
  have rest := card_sdiff_add_card_eq_card la
  refine ⟨j,by omega,by omega,?_⟩
  intro x hx
  refine live_mem.mpr ⟨mem_union_left _ hx,?_⟩
  rcases mem_union.mp hx with xa|xb
  · exact ⟨y,.inl xa,.inr yb,.inr yc,.inr yd⟩
  exact ⟨z,.inr za,.inl xb,.inr zc,.inr zd⟩

/-- Every prescribed distant pair admits this choice of anchors. -/
theorem select (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (mn : Minima H R)
    (pos : 0 < (quad R).card) (rho : ρ+(quad R).card=3*(k-T))
    (room : 2*ρ + k%2 < k-T)
    (a : A∈H) (d : D∈H) (far : (A ∩ D).card+T ≤ k) :
    ∃ K : Frame α, K.a = A ∧ K.d = D ∧ Ready H K k T (quad R).card := by
  have old := Spreading.strict_pressure hp hr un margin tk mn pos
  have ka := un A a
  have kd := un D d
  have split := card_sdiff_add_card_inter D A
  rw [inter_comm D A] at split
  obtain ⟨L,il,la,cl⟩ := exists_subsuperset_card_eq
    (n := (k+1)/2) (show A ∩ D ⊆ A from inter_subset_left) (by omega) (by omega)
  obtain ⟨J,jd,cj⟩ := exists_subset_card_eq (s := D \ A) (n := T-(k+1)/2) (by omega)
  obtain ⟨K,ka',kd',bl,cr,_,j⟩ := SpreadBridge.prescribed hp hr un margin a d la cl jd cj
  subst A D
  obtain ⟨_,u,v,_⟩ := j.1
  have empty : K.a ∩ K.b ∩ K.c = ∅ := j.2.1
  have bound := NucleoMenor.amplitud hr un a u v d mn (by omega)
    (by rw [empty,empty_inter,card_empty]; exact pos)
  refine ⟨K,rfl,rfl,ready un margin j far ?_ la cl il bl cr room (by omega)⟩
  unfold FocusBridge.base
  omega


/-- The ceiling of twice the excess of T over the three-quarter threshold. -/
def bonus (k T : ℕ) := (4*T+1-3*k)/2

/-- Only the points of the chosen overlap touched by the last three
positions must be paid for. All remaining room gives an additional gain. -/
theorem payment (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (mn : Minima H R) (rdy : Ready H K k T (quad R).card)
    (zu : cut K K.d ⊆ U) (zv : cut K K.d ⊆ V) (sub : U ∪ V ⊆ K.d)
    (cost : (U ∪ V).card = T+b)
    (fu : F ∈ SplitVetos.Replies H U) (gv : G ∈ SplitVetos.Replies H V) :
    (quad R).card + bonus k T + b +
      (k/2 - ((K.a ∩ K.b) ∩ (K.d ∪ F ∪ G)).card) ≤
        (F ∩ G ∩ side K K.d).card ∧
    Hits H (cut K K.d ∪ (F ∩ G ∩ side K K.d)) := by
  obtain ⟨f,fd⟩ := fu
  obtain ⟨g,gd⟩ := gv
  have fz := fd.mono_right zu
  have gz := gd.mono_right zv
  obtain ⟨a,row,_,d⟩ := rdy.joint.1
  have low : K.d ∩ (K.a ∪ K.b) ⊆ cut K K.d := by
    intro x hx
    obtain ⟨xd,xa⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨rdy.alive xa,xd⟩
  have df := fz.mono_right low
  have dg := gz.mono_right low
  have small := (card_le_card (show K.a ∩ K.b ∩ F ∩ G ⊆ K.a ∩ K.b from
    inter_subset_left.trans inter_subset_left)).trans_lt rdy.small
  have pay := FiveCost.fine hr mn a row d f g df dg small
  have ext := SplitVetos.residual sub fd gd
  rw [cost,un _ d] at ext
  have inside : F ∩ G ∩ (K.a ∪ K.b) ⊆ F ∩ G ∩ side K K.d := by
    intro x hx
    obtain ⟨xfg,xab⟩ := mem_inter.mp hx
    have nd : x ∉ K.d := fun xd =>
      disjoint_left.mp df (mem_inter.mp xfg).1 (mem_inter.mpr ⟨xd,xab⟩)
    exact mem_inter.mpr ⟨xfg,mem_sdiff.mpr ⟨rdy.alive xab,nd⟩⟩
  have size := card_le_card inside
  have lim := (card_le_card (show (K.a ∩ K.b) ∩ (K.d ∪ F ∪ G) ⊆ K.a ∩ K.b from
    inter_subset_left)).trans rdy.cap
  refine ⟨?_,FocusBridge.transversal hp rdy.joint.1 rdy.joint.2.1 (fourth K) f fz g gz⟩
  unfold bonus
  omega

/-- Two classes of responses are independently resistant. Every pair
across the classes obeys the price and gives a genuine transversal. -/
def Gain (H : Set (Finset α)) (K : Frame α) (k T q b : ℕ) : Prop :=
  let Z := cut K K.d
  let Y := side K K.d
  let r := (T-Z.card-b)/2
  ∃ U V : Finset α, Z ⊆ U ∧ Z ⊆ V ∧ U ⊆ K.d ∧ V ⊆ K.d ∧ (U ∪ V).card = T+b ∧
    Resiste (SplitVetos.Replies H U) (r+1) ∧ Resiste (SplitVetos.Replies H V) (r+1) ∧
    ∀ F ∈ SplitVetos.Replies H U, ∀ G ∈ SplitVetos.Replies H V,
      q + bonus k T + b + (k/2 - ((K.a ∩ K.b) ∩ (K.d ∪ F ∪ G)).card) ≤
        (F ∩ G ∩ Y).card ∧ Hits H (Z ∪ (F ∩ G ∩ Y))

theorem gain (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (mn : Minima H R) (rdy : Ready H K k T (quad R).card)
    (zb : (cut K K.d).card + b ≤ T) (dk : T+b ≤ k) :
    Gain H K k T (quad R).card b := by
  have zd : cut K K.d ⊆ K.d := inter_subset_right
  have kd := un _ rdy.joint.1.2.2.2
  obtain ⟨U,V,zu,zv,ud,vd,c,ru,rv⟩ := SplitVetos.split hr zd zb (dk.trans_eq kd.symm)
  exact ⟨U,V,zu,zv,ud,vd,c,ru,rv,fun _ f _ g =>
    payment hp hr un margin mn rdy zu zv (union_subset ud vd) c f g⟩

/-- A fixed frame per prescribed first row. The same frame works for
the whole trade-off, from the largest reserve to the largest payment. -/
theorem every (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (mn : Minima H R)
    (pos : 0 < (quad R).card) (rho : ρ+(quad R).card=3*(k-T))
    (room : 2*ρ + k%2 < k-T) (a : A∈H) :
    ∃ K : Frame α, K.a = A ∧ (A ∩ K.d).card+T ≤ k ∧ Ready H K k T (quad R).card ∧
      ∀ b ≤ SpreadBridge.reserve k T, Gain H K k T (quad R).card b := by
  obtain ⟨D,d,far⟩ := Spreading.distant hr un tk a
  obtain ⟨K,ka,kd,rdy⟩ := select hp hr un margin tk mn pos rho room a d far
  refine ⟨K,ka,by rw [kd]; exact far,rdy,?_⟩
  intro b lim
  obtain ⟨_,_,_,_,_,_,cost,_⟩ := rdy.joint
  have old := Spreading.strict_pressure hp hr un margin tk mn pos
  unfold SpreadBridge.reserve at cost lim
  exact gain hp hr un margin mn rdy (by omega) (by omega)

#print axioms ready
#print axioms select
#print axioms payment
#print axioms gain
#print axioms every
end LiveGain
