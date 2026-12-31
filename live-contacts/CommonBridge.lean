import Optimal
import UniversalGain
import TriplePrice

/-!
One common veto for the exterior intersection estimates, the live
projection and the two-class contact theorem. The same replies satisfy
all three conclusions. The class with large contacts retains part of
the resistance. No list of bounded degree in that class is postulated.
Research directed by Fernando Moreno Ruiz.
-/
namespace CommonBridge
open Finset Cobertura Seis CrossTraces FocusBridge UniversalGain
open Contact (avoiding excess)
variable {α : Type*} [DecidableEq α] {H M : Set (Finset α)}
variable {A D F G J L W Z : Finset α} {K : Frame α} {R : Lista α}
variable {k T q j : ℕ}

/-- The extra resistance of the contact class is measured relative to
the initial common veto. All statements are about the same subfamily. -/
def Contacts (H : Set (Finset α)) (Z : Finset α) (k T j : ℕ) : Prop :=
  ∃ M ⊆ avoiding H Z, Resiste M (j/2+1) ∧
    (∀ F ∈ M, ∀ G ∈ M, 5*T < 9*(F ∩ G).card) ∧
    ∀ R : Lista α, (∀ i, R i ∈ M) →
      (∀ i, 25*T < 18*k+9*excess R i) ∧
      ((∀ x, (occ R x).card ≤ 4) → 25*T < 18*k+6*(quad R).card)

theorem contacts (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k ≤ 4*T) (d : D ∈ H) (zd : Z ⊆ D) (size : Z.card+j=T)
    (room : 27*(k-Z.card) ≤ 10*T) :
    Contacts H Z k T j := by
  obtain ⟨M,sub,res,pairwise⟩ :=
    Contact.Cluster.narrow hp hr un margin d zd (by omega) room
  refine ⟨M,sub,fun W h => res W (by omega),pairwise,?_⟩
  intro R rows
  have rk (i : Idx) := un _ (sub (rows i)).1
  exact ⟨fun i => (Contact.Cluster.each_position rk pairwise rows i).2,
    fun cap => (Contact.Cluster.capped_list rk pairwise rows cap).2⟩

/-- An arbitrary common veto leaves an exterior triple charge even for
zero minimum. The charged points need not belong to the initial union. -/
theorem exterior (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k ≤ 4*T) (tk : T ≤ k) (d : D ∈ H) (zd : Z ⊆ D) (size : Z.card+j=T)
    (range : j ≤ (4*T-3*k)/2)
    (f : F ∈ avoiding H Z) (g : G ∈ avoiding H Z) (h : J ∈ avoiding H Z) :
    (4*T-3*k)/2-j+1 ≤ ((F ∩ G ∩ J) \ D).card ∧
    (4*T-3*k)/2+1 ≤ ((F ∩ G) \ D).card ∧
    (4*T-3*k)/2+j+1 ≤ (F \ D).card := by
  have n := card_sdiff_add_card_eq_card zd
  have kd := un D d
  have eq : D \ (D \ Z) = Z := by
    ext x
    have := fun h : x ∈ Z => zd h
    simp only [mem_sdiff]
    grind
  exact TriplePrice.replies hp hr un margin tk d (U:=D \ Z) sdiff_subset (by omega) range
    f.1 (by rw [eq]; exact f.2) g.1 (by rw [eq]; exact g.2) h.1 (by rw [eq]; exact h.2)

/-- The whole pair estimate for one common veto. Its gain is the
half-excess minus the number of veto points still available. -/
theorem charge (hr : Resiste H (T+1)) (mn : Minima H R) (rows : K.In H)
    (et : EmptyTriple K) (margin : 3*k ≤ 4*T) (dk : K.d.card=k)
    (ab : (K.a ∩ K.b).card ≤ k/2) (ac : (K.a ∩ K.c).card ≤ (k+1)/2)
    (zd : Z ⊆ K.d) (low : K.d ∩ FocusBridge.base K ⊆ Z) (size : Z.card+j=T)
    (range : j ≤ (4*T-3*k)/2) (f : F ∈ avoiding H Z) (g : G ∈ avoiding H Z) :
    Bill K F G k (quad R).card ((4*T-3*k)/2-j) := by
  by_cases pos : 0 < (quad R).card
  · have sub : Z ∪ Z ⊆ K.d := union_subset zd zd
    have cut := SplitVetos.residual sub f.2 g.2
    rw [union_idempotent] at cut
    exact bill hr mn pos rows et margin ab ac f.1 g.1 (f.2.mono_right low)
      (g.2.mono_right low) (by omega)
  exact .inl (by omega)

/-- This disjointness is also the input required by Partners.joint. -/
theorem live_reply (low : K.d ∩ FocusBridge.base K ⊆ Z)
    (f : F ∈ avoiding H Z) : Disjoint F (cut K K.d) := by
  apply f.2.mono_right
  intro x hx
  obtain ⟨xl,xd⟩ := mem_inter.mp hx
  exact low (mem_inter.mpr ⟨xd,(live_mem.mp xl).1⟩)

/-- The same three replies have one common live point. It need not be
all of the exterior triple intersection estimated above. -/
theorem common_live (hp : P7 H) (rows : K.In H) (et : EmptyTriple K)
    (low : K.d ∩ FocusBridge.base K ⊆ Z)
    (f : F ∈ avoiding H Z) (g : G ∈ avoiding H Z) (h : J ∈ avoiding H Z) :
    (F ∩ G ∩ J ∩ side K K.d).Nonempty := by
  obtain ⟨x,xf,xg,xj⟩ := (exact_test et (fourth K) (live_reply low f)
    (live_reply low g) (live_reply low h)).mp (FocusBridge.seven hp rows f.1 g.1 h.1)
  exact ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨mem_inter.mpr
    ⟨(mem_inter.mp xf).1,(mem_inter.mp xg).1⟩,(mem_inter.mp xj).1⟩,(mem_inter.mp xf).2⟩⟩

/-- All conclusions refer to the same veto and the same four rows.
Points in the exterior of D need not be live. The pair charge records
the possible defect of projecting into the live side explicitly. -/
structure Layer (H : Set (Finset α)) (K : Frame α) (Z : Finset α) (k T q j : ℕ) : Prop where
  low : K.d ∩ FocusBridge.base K ⊆ Z
  sub : Z ⊆ K.d
  size : Z.card+j=T
  res : Resiste (avoiding H Z) (j+1)
  live_input : ∀ F ∈ avoiding H Z, Disjoint F (cut K K.d)
  three : ∀ F ∈ avoiding H Z, ∀ G ∈ avoiding H Z, ∀ J ∈ avoiding H Z,
    (F ∩ G ∩ J ∩ side K K.d).Nonempty ∧
    (4*T-3*k)/2-j+1 ≤ ((F ∩ G ∩ J) \ K.d).card ∧
    (4*T-3*k)/2+1 ≤ ((F ∩ G) \ K.d).card ∧ (4*T-3*k)/2+j+1 ≤ (F \ K.d).card
  pair : ∀ F ∈ avoiding H Z, ∀ G ∈ avoiding H Z,
    Hits H (cut K K.d ∪ (F ∩ G ∩ side K K.d)) ∧
    (4*T-3*k)/2 + (dead K).card + 1 ≤ (F ∩ G ∩ side K K.d).card ∧
    Bill K F G k q ((4*T-3*k)/2-j) ∧
    q + min q ((4*T-3*k)/2-j) ≤ (hits K F G).card ∧
    q + min q ((4*T-3*k)/2-j) ≤ (F ∩ G ∩ side K K.d).card + defect K F G k
  cluster : Contacts H Z k T j

theorem layer (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k ≤ 4*T) (tk : T ≤ k) (mn : Minima H R)
    (joint : SpreadBridge.Joint H K k T)
    (ab : (K.a ∩ K.b).card ≤ k/2) (ac : (K.a ∩ K.c).card ≤ (k+1)/2)
    (zd : Z ⊆ K.d) (low : K.d ∩ FocusBridge.base K ⊆ Z) (size : Z.card+j=T)
    (range : j ≤ (4*T-3*k)/2) (room : 27*(k-Z.card) ≤ 10*T) :
    Layer H K Z k T (quad R).card j := by
  have rows := joint.1
  have et := joint.2.1
  have d := rows.2.2.2
  have all := contacts hp hr un margin d zd size room
  have sub : ∀ F ∈ avoiding H Z, Disjoint F (cut K K.d) := fun _ h => live_reply low h
  refine ⟨low,zd,size,fun W h => Contact.inherits hr Z W (by omega),sub,?_,?_,all⟩
  · intro F f G g J h
    exact ⟨common_live hp rows et low f g h,exterior hp hr un margin tk d zd size range f g h⟩
  · intro F f G g
    obtain ⟨_,_,_,_,_,_,_,_,_,_,pair,_⟩ := joint
    obtain ⟨live,cov⟩ := pair F f.1 (sub _ f) G g.1 (sub _ g)
    have pay := charge hr mn rows et margin (un _ d) ab ac zd low size range f g
    exact ⟨cov,live,pay,pay.whole,pay.net⟩

/-- At the ceiling of 3k/4 the full residual class has resistance
floor((4T-3k)/4)+1. Its contact subclass has resistance
floor((4T-3k)/8)+1. The veto may be extended in every possible way. -/
theorem prescribed (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (mn : Minima H R)
    (a : A∈H) (d : D∈H) (la : L ⊆ A) (cl : L.card=(k+1)/2) (wd : W ⊆ D \ A)
    (cw : W.card=T-(k+1)/2) :
    ∃ K : Frame α, K.a = A ∧ K.d = D ∧
      Disjoint K.b L ∧ Disjoint K.c (A \ L) ∧ W ⊆ D \ FocusBridge.base K ∧
      SpreadBridge.Joint H K k T ∧
      (∃ Z, K.d ∩ FocusBridge.base K ⊆ Z ∧ Z ⊆ K.d ∧ Z.card = (3*k+3)/4) ∧
      ∀ Z, K.d ∩ FocusBridge.base K ⊆ Z → Z ⊆ K.d → Z.card = (3*k+3)/4 →
        Layer H K Z k T (quad R).card ((4*T-3*k)/4) := by
  obtain ⟨K,ka,kd,bl,cr,wx,joint⟩ := SpreadBridge.prescribed hp hr un margin a d la cl wd cw
  subst A D
  obtain ⟨ab,ac⟩ := UniversalGain.halves (K:=K) (un _ a) la cl bl cr
  have card := un _ d
  have miss := joint.2.2.2.1
  have split := card_sdiff_add_card_inter K.d (FocusBridge.base K)
  obtain ⟨Z,low,sub,size⟩ := exists_subsuperset_card_eq
    (n := (3*k+3)/4) (show K.d ∩ FocusBridge.base K ⊆ K.d from inter_subset_left)
    (by omega) (by omega)
  refine ⟨K,rfl,rfl,bl,cr,wx,joint,⟨Z,low,sub,size⟩,?_⟩
  intro U xu ud sz
  exact layer hp hr un (by omega) tk mn joint ab ac ud xu (by omega) (by omega) (by omega)

/-- Every first row has such a simultaneous choice, even at q=0. -/
theorem every (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (mn : Minima H R) (a : A ∈ H) :
    ∃ K : Frame α, K.a = A ∧ (A ∩ K.d).card+T ≤ k ∧ SpreadBridge.Joint H K k T ∧
      ∃ Z : Finset α, Z.card = (3*k+3)/4 ∧
        Layer H K Z k T (quad R).card ((4*T-3*k)/4) := by
  obtain ⟨D,d,far⟩ := Spreading.distant hr un tk a
  have split := card_sdiff_add_card_inter D A
  rw [inter_comm D A,un D d] at split
  obtain ⟨L,la,cl⟩ := exists_subset_card_eq (s:=A) (n:=(k+1)/2) (by rw [un _ a]; omega)
  obtain ⟨W,wd,cw⟩ := exists_subset_card_eq (s:=D \ A) (n:=T-(k+1)/2) (by omega)
  obtain ⟨K,ka,kd,_,_,_,joint,⟨Z,xz,zd,sz⟩,all⟩ :=
    prescribed hp hr un margin tk mn a d la cl wd cw
  exact ⟨K,ka,by rw [kd]; exact far,joint,Z,sz,all Z xz zd sz⟩

#print axioms contacts
#print axioms exterior
#print axioms charge
#print axioms live_reply
#print axioms common_live
#print axioms layer
#print axioms prescribed
#print axioms every
end CommonBridge
