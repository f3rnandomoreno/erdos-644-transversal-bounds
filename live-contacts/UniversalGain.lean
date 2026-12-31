import SplitVetos
import LiveMinimum
import SpreadBridge

/-!
Two independent choices of veto inside the fourth row. The half of A
is arbitrary. Both replies are allowed to be the very same row. The
five-row charge uses the full exterior of D in the first three rows.
The exact possible loss on projecting to live points is kept separate.
Research directed by Fernando Moreno Ruiz.
-/
namespace UniversalGain
open Finset Cobertura Seis CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D F G L J U V W : Finset α} {K : Frame α} {R : Lista α}
variable {k T q b : ℕ}

def hits (K : Frame α) (F G : Finset α) :=
  F ∩ G ∩ (FocusBridge.base K \ K.d)

noncomputable def lost (K : Frame α) (F G W : Finset α) :=
  (F ∩ G ∩ (W \ K.d)) \ live K

/-- Only common private points of the two replies can be lost when
passing from the whole exterior to the live part. -/
theorem private_only (mn : Minima H R) (pos : 0 < (quad R).card) (rows : K.In H)
    (sub : W ⊆ FocusBridge.base K) {x : α} (hx : x ∈ lost K F G W) :
    x ∈ F ∧ x ∈ G ∧ x ∈ W ∧ x ∉ K.d ∧ K.deg x = 1 := by
  obtain ⟨hit,dead⟩ := mem_sdiff.mp hx
  obtain ⟨fg,wd⟩ := mem_inter.mp hit
  obtain ⟨xw,nd⟩ := mem_sdiff.mp wd
  have one : K.deg x < 2 := by
    by_contra! h
    exact dead (LiveMinimum.degree_live mn pos rows h)
  refine ⟨(mem_inter.mp fg).1,(mem_inter.mp fg).2,xw,nd,?_⟩
  have atLeast := sub xw
  simp only [FocusBridge.base,mem_union] at atLeast
  unfold Frame.deg Amplitud.grado Amplitud.ind at one ⊢
  split_ifs at one ⊢ <;> grind

/-- Both old cores pay. The two sets are disjoint, and every one
of their members is live. -/
theorem two_cores (mn : Minima H R) (pos : 0 < (quad R).card) (rows : K.In H)
    (et : EmptyTriple K)
    (fd : Disjoint F (K.d ∩ FocusBridge.base K))
    (ab : (quad R).card ≤ (K.a ∩ K.b ∩ F ∩ G).card)
    (ac : (quad R).card ≤ (K.a ∩ K.c ∩ F ∩ G).card) :
    2*(quad R).card ≤ (F ∩ G ∩ side K K.d).card := by
  have empty : K.a ∩ K.b ∩ K.c = ∅ := et
  have dis : Disjoint (K.a ∩ K.b ∩ F ∩ G) (K.a ∩ K.c ∩ F ∩ G) := by
    refine disjoint_left.mpr ?_
    intro x h g
    have e : x ∈ K.a ∩ K.b ∩ K.c := by
      simp only [mem_inter] at h g ⊢
      grind
    rw [empty] at e
    exact notMem_empty _ e
  have inc : (K.a ∩ K.b ∩ F ∩ G) ∪ (K.a ∩ K.c ∩ F ∩ G) ⊆ F ∩ G ∩ side K K.d := by
    intro x hx
    simp only [mem_union,mem_inter] at hx
    have xa : x ∈ K.a := by grind
    have xf : x ∈ F := by grind
    have xg : x ∈ G := by grind
    have ge : 2 ≤ K.deg x := by
      unfold Frame.deg Amplitud.grado Amplitud.ind
      split_ifs <;> grind
    have l := LiveMinimum.degree_live mn pos rows ge
    have nd : x ∉ K.d := fun d =>
      disjoint_left.mp fd xf (mem_inter.mpr ⟨d,mem_union_left _ (mem_union_left _ xa)⟩)
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨xf,xg⟩,mem_sdiff.mpr ⟨l,nd⟩⟩
  have n := card_le_card inc
  rw [card_union_of_disjoint dis] at n
  omega

/-- Points of an old intersection that do not contribute to the
five-row price can compensate for dead points. -/
def saved (K : Frame α) (F G W : Finset α) := W \ (K.d ∪ F ∪ G)

/-- A deficient old core forces a contribution in just the two
chosen rows, without using any hypothesis on the other anchor. -/
theorem five_pay (hr : Resiste H (T+1)) (mn : Minima H R)
    (a : A ∈ H) (u : U ∈ H) (d : K.d ∈ H) (f : F ∈ H) (g : G ∈ H)
    (incl : A ∪ U ⊆ FocusBridge.base K)
    (fd : Disjoint F (K.d ∩ FocusBridge.base K))
    (gd : Disjoint G (K.d ∩ FocusBridge.base K))
    (small : (A ∩ U ∩ F ∩ G).card < (quad R).card) :
    (quad R).card + T + (saved K F G (A ∩ U)).card ≤ (A ∩ U).card + (K.d ∩ F ∩ G).card +
      (F ∩ G ∩ ((A ∪ U) \ K.d)).card := by
  have sub : K.d ∩ (A ∪ U) ⊆ K.d ∩ FocusBridge.base K :=
    inter_subset_inter (Subset.refl _) incl
  have pay := FiveCost.fine hr mn a u d f g (fd.mono_right sub) (gd.mono_right sub) small
  have eq : F ∩ G ∩ (A ∪ U) = F ∩ G ∩ ((A ∪ U) \ K.d) := by
    ext x
    constructor
    · intro h
      obtain ⟨fg,xu⟩ := mem_inter.mp h
      have nd : x ∉ K.d := fun xd =>
        disjoint_left.mp fd (mem_inter.mp fg).1 (mem_inter.mpr ⟨xd,incl xu⟩)
      exact mem_inter.mpr ⟨fg,mem_sdiff.mpr ⟨xu,nd⟩⟩
    · exact fun h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩
  rw [eq] at pay
  have := card_sdiff_add_card_inter (A ∩ U) (K.d ∪ F ∪ G)
  unfold saved
  omega

/-- With either an arbitrary or a balanced choice of the half, at least
one of the three following charges is available. -/
def Bill (K : Frame α) (F G : Finset α) (k q b : ℕ) : Prop :=
  2*q ≤ (F ∩ G ∩ side K K.d).card ∨
  q + b + k%2 + (saved K F G (K.a ∩ K.b)).card ≤ (F ∩ G ∩ ((K.a ∪ K.b) \ K.d)).card ∨
  q + b + (saved K F G (K.a ∩ K.c)).card ≤ (F ∩ G ∩ ((K.a ∪ K.c) \ K.d)).card

theorem bill (hr : Resiste H (T+1)) (mn : Minima H R) (pos : 0 < (quad R).card)
    (rows : K.In H) (et : EmptyTriple K) (margin : 3*k ≤ 4*T)
    (ab : (K.a ∩ K.b).card ≤ k/2) (ac : (K.a ∩ K.c).card ≤ (k+1)/2)
    (f : F ∈ H) (g : G ∈ H)
    (fd : Disjoint F (K.d ∩ FocusBridge.base K))
    (gd : Disjoint G (K.d ∩ FocusBridge.base K))
    (room : (K.d ∩ F ∩ G).card + T + b ≤ k+(4*T-3*k)/2) :
    Bill K F G k (quad R).card b := by
  obtain ⟨a,u,v,d⟩ := rows
  by_cases h : (K.a ∩ K.b ∩ F ∩ G).card < (quad R).card
  · have cost := five_pay hr mn a u d f g subset_union_left fd gd h
    exact .inr (.inl (by omega))
  by_cases l : (K.a ∩ K.c ∩ F ∩ G).card < (quad R).card
  · have inc : K.a ∪ K.c ⊆ FocusBridge.base K :=
      union_subset_union subset_union_left (Subset.refl _)
    have cost := five_pay hr mn a v d f g inc fd gd l
    exact .inr (.inr (by omega))
  exact .inl (two_cores mn pos ⟨a,u,v,d⟩ et fd (by omega) (by omega))

/-- The uniform gain on the whole exterior needs no bound on q/k. -/
theorem Bill.whole (pay : Bill K F G k q b) :
    q + min q b ≤ (hits K F G).card := by
  have ly : side K K.d ⊆ FocusBridge.base K \ K.d :=
    sdiff_subset_sdiff (fun _ hx => (live_mem.mp hx).1) (Subset.refl _)
  have by' : (K.a ∪ K.b) \ K.d ⊆ FocusBridge.base K \ K.d :=
    sdiff_subset_sdiff subset_union_left (Subset.refl _)
  have cy : (K.a ∪ K.c) \ K.d ⊆ FocusBridge.base K \ K.d :=
    sdiff_subset_sdiff (union_subset_union subset_union_left (Subset.refl _)) (Subset.refl _)
  have up {W : Finset α} (w : W ⊆ FocusBridge.base K \ K.d) :
      (F ∩ G ∩ W).card ≤ (hits K F G).card :=
    card_le_card (inter_subset_inter (Subset.refl _) w)
  rcases pay with e|e|e
  · have := up ly
    omega
  · have := up by'
    omega
  · have := up cy
    omega

/-- In a five-row branch only the dead part in the two charged
positions may need to be subtracted. -/
theorem Bill.transfer (pay : Bill K F G k q b) :
    let y := (F ∩ G ∩ side K K.d).card
    2*q ≤ y ∨
    q + b + k%2 + (saved K F G (K.a ∩ K.b)).card ≤ y + (lost K F G (K.a ∪ K.b)).card ∨
    q + b + (saved K F G (K.a ∩ K.c)).card ≤ y + (lost K F G (K.a ∪ K.c)).card := by
  intro y
  have split (W : Finset α) :
      (F ∩ G ∩ (W \ K.d)).card ≤ y + (lost K F G W).card := by
    have dec := card_sdiff_add_card_inter (F ∩ G ∩ (W \ K.d)) (live K)
    have sub : F ∩ G ∩ (W \ K.d) ∩ live K ⊆ F ∩ G ∩ side K K.d := by
      intro x hx
      simp only [side,mem_inter,mem_sdiff] at hx ⊢
      grind
    have count := card_le_card sub
    unfold lost y
    omega
  rcases pay with e|e|e
  · exact .inl e
  · exact .inr (.inl (e.trans (split _)))
  · exact .inr (.inr (e.trans (split _)))

/-- An empty loss on the whole exterior suffices for the same
estimate on the live side. -/
theorem Bill.live_if (pay : Bill K F G k q b)
    (alive : hits K F G ⊆ live K) :
    q + min q b ≤ (F ∩ G ∩ side K K.d).card := by
  apply pay.whole.trans
  apply card_le_card
  intro x hx
  have l := alive hx
  obtain ⟨fg,xw⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨fg,mem_sdiff.mpr ⟨l,(mem_sdiff.mp xw).2⟩⟩

/-- The split works for any prescribed half, without regard to where
the fourth row meets the first one. -/
theorem halves (ka : K.a.card = k) (la : L ⊆ K.a) (cl : L.card=(k+1)/2)
    (bl : Disjoint K.b L) (cr : Disjoint K.c (K.a \ L)) :
    (K.a ∩ K.b).card ≤ k/2 ∧ (K.a ∩ K.c).card ≤ (k+1)/2 := by
  have ab : K.a ∩ K.b ⊆ K.a \ L := by
    intro x h
    obtain ⟨xa,xb⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨xa,disjoint_left.mp bl xb⟩
  have ac : K.a ∩ K.c ⊆ L := by
    intro x h
    obtain ⟨xa,xc⟩ := mem_inter.mp h
    by_contra no
    exact disjoint_left.mp cr xc (mem_sdiff.mpr ⟨xa,no⟩)
  have p := card_le_card ab
  have q' := card_le_card ac
  have n := card_sdiff_add_card_eq_card la
  omega

/-- The excess over the two compensation terms is the only loss
needed in the conclusion for live points. -/
noncomputable def defect (K : Frame α) (F G : Finset α) (k : ℕ) :=
  max ((lost K F G (K.a ∪ K.b)).card - (saved K F G (K.a ∩ K.b)).card - k%2)
      ((lost K F G (K.a ∪ K.c)).card - (saved K F G (K.a ∩ K.c)).card)

theorem Bill.net (pay : Bill K F G k q b) :
    q + min q b ≤ (F ∩ G ∩ side K K.d).card + defect K F G k := by
  have tr := pay.transfer
  dsimp only at tr
  unfold defect
  omega

/-- Two independently resistant classes, with the same four rows
and the same support for all cross pairs. -/
def TwoClasses (H : Set (Finset α)) (K : Frame α) (k T q b : ℕ) : Prop :=
  let Z := K.d ∩ FocusBridge.base K
  let r := (T-Z.card-b)/2
  ∃ U V : Finset α, Z ⊆ U ∧ Z ⊆ V ∧ U ⊆ K.d ∧ V ⊆ K.d ∧ (U ∪ V).card = T+b ∧
    Resiste (SplitVetos.Replies H U) (r+1) ∧ Resiste (SplitVetos.Replies H V) (r+1) ∧
    ∀ F ∈ SplitVetos.Replies H U, ∀ G ∈ SplitVetos.Replies H V,
      Bill K F G k q ((4*T-3*k)/2+b) ∧
      q + min q ((4*T-3*k)/2+b) ≤ (hits K F G).card ∧
      q + min q ((4*T-3*k)/2+b) ≤ (F ∩ G ∩ side K K.d).card + defect K F G k

theorem two_classes (hr : Resiste H (T+1)) (mn : Minima H R) (pos : 0 < (quad R).card)
    (rows : K.In H) (et : EmptyTriple K) (margin : 3*k ≤ 4*T)
    (ab : (K.a ∩ K.b).card ≤ k/2) (ac : (K.a ∩ K.c).card ≤ (k+1)/2)
    (dk : K.d.card=k) (cost : (K.d ∩ FocusBridge.base K).card+b ≤ T) (fit : T+b ≤ k) :
    TwoClasses H K k T (quad R).card b := by
  obtain ⟨U,V,zu,zv,ud,vd,sz,h₁,h₂⟩ :=
    SplitVetos.split hr inter_subset_left cost (by rw [dk]; exact fit)
  refine ⟨U,V,zu,zv,ud,vd,sz,h₁,h₂,?_⟩
  rintro F ⟨f,fu⟩ G ⟨g,gv⟩
  have small := SplitVetos.residual (union_subset ud vd) fu gv
  have pay := bill (b := (4*T-3*k)/2+b) hr mn pos rows et margin ab ac f g
    (fu.mono_right zu) (gv.mono_right zv) (by omega)
  exact ⟨pay,pay.whole,pay.net⟩

/-- Every prescribed half and common veto from SpreadRows are allowed.
The two extra vetoes can be chosen after the four rows are fixed. -/
theorem prescribed (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (mn : Minima H R) (pos : 0 < (quad R).card)
    (a : A∈H) (d : D∈H) (la : L ⊆ A) (cl : L.card=(k+1)/2) (jd : J ⊆ D \ A)
    (cj : J.card=T-(k+1)/2) :
    ∃ K : Frame α, K.a = A ∧ K.d = D ∧
      Disjoint K.b L ∧ Disjoint K.c (A \ L) ∧ J ⊆ D \ FocusBridge.base K ∧
      SpreadBridge.Joint H K k T ∧ (K.d ∩ FocusBridge.base K).card + (4*T-3*k)/2 ≤ T ∧
      ∀ b : ℕ, (K.d ∩ FocusBridge.base K).card+b ≤ T → T+b ≤ k →
        TwoClasses H K k T (quad R).card b := by
  obtain ⟨K,ka,kd,bl,cr,jx,j⟩ := SpreadBridge.prescribed hp hr un margin a d la cl jd cj
  subst A D
  obtain ⟨ab,ac⟩ := halves (K:=K) (un _ a) la cl bl cr
  have card := un _ d
  have miss := j.2.2.2.1
  have split := card_sdiff_add_card_inter K.d (FocusBridge.base K)
  refine ⟨K,rfl,rfl,bl,cr,jx,j,by omega,?_⟩
  intro b cost fit
  exact two_classes hr mn pos j.1 j.2.1 (by omega) ab ac card cost fit

#print axioms private_only
#print axioms two_cores
#print axioms five_pay
#print axioms bill
#print axioms Bill.whole
#print axioms Bill.transfer
#print axioms Bill.live_if
#print axioms halves
#print axioms Bill.net
#print axioms two_classes
#print axioms prescribed
end UniversalGain
