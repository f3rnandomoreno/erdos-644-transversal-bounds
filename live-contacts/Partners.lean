import SpreadBridge

/-!
Switch the side of a cut after one actual reply. In particular a small
remaining avoidance budget does not force the individual live bound to
degenerate. A cover for the entire original family remains explicit.
Project directed by Fernando Moreno Ruiz.
-/
namespace Partners
open Finset Cobertura CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {K : Frame α} {Z X U V F G J : Finset α} {T k : ℕ}

noncomputable def nbr (K : Frame α) (Z X : Finset α) : Finset α := by
  classical
  exact (cut K Z).filter fun z => ∃ x ∈ X, K.covers x z

theorem mem_nbr {z : α} : z ∈ nbr K Z X ↔
    z ∈ cut K Z ∧ ∃ x ∈ X, K.covers x z := by
  classical
  exact mem_filter

theorem sub (K : Frame α) (Z X : Finset α) :
    nbr K Z X ⊆ cut K Z := fun _ h => (mem_nbr.mp h).1

theorem mono (s : U ⊆ V) : nbr K Z U ⊆ nbr K Z V := by
  intro z h
  obtain ⟨hz,x,hx,cov⟩ := mem_nbr.mp h
  exact mem_nbr.mpr ⟨hz,x,s hx,cov⟩

/-- All covering pairs of the four rows and F can be oriented this way. -/
theorem orient (et : EmptyTriple K) (block : Blocks K Z)
    (fd : Disjoint F (cut K Z)) (h : Covered K F G J) :
    ∃ x z, x ∈ F ∩ side K Z ∧ z ∈ cut K Z ∧ K.covers x z ∧
      (x ∈ G ∨ z ∈ G) ∧ (x ∈ J ∨ z ∈ J) := by
  obtain ⟨x,y,cov,hf,hg,hj⟩ := h
  have inF {a b : α} (c : K.covers a b) (af : a ∈ F ∨ b ∈ F)
      (bz : b ∈ cut K Z) : a ∈ F ∩ side K Z := by
    have f := af.resolve_right fun e => disjoint_left.mp fd e bz
    have l := endpoint et c
    exact mem_inter.mpr ⟨f,mem_sdiff.mpr ⟨l,fun az =>
      disjoint_left.mp fd f (mem_inter.mpr ⟨l,az⟩)⟩⟩
  rcases trimmed et block x y cov with xz|yz
  · exact ⟨y,x,inF cov.flip hf.symm xz,xz,cov.flip,hg.symm,hj.symm⟩
  exact ⟨x,y,inF cov hf yz,yz,cov,hg,hj⟩

/-- The second reply need only miss the partners of the first trace.
Keep only partners of the surviving part of the trace in the cover. -/
theorem forward (hp : P7 H) (rows : K.In H) (et : EmptyTriple K)
    (block : Blocks K Z) (f : F ∈ H) (fd : Disjoint F (cut K Z))
    (g : G ∈ H) (gd : Disjoint G (nbr K Z (F ∩ side K Z))) :
    Hits H (((F ∩ side K Z) ∩ G) ∪ nbr K Z ((F ∩ side K Z) ∩ G)) := by
  intro J j
  obtain ⟨x,z,hx,hz,cov,hg,hj⟩ := orient et block fd (FocusBridge.seven hp rows f g j)
  have xg := hg.resolve_right fun zg =>
    disjoint_left.mp gd zg (mem_nbr.mpr ⟨hz,x,hx,cov⟩)
  have keep := mem_inter.mpr ⟨hx,xg⟩
  rcases hj with xj|zj
  · exact ⟨x,mem_inter.mpr ⟨xj,mem_union_left _ keep⟩⟩
  exact ⟨z,mem_inter.mpr ⟨zj,mem_union_right _ (mem_nbr.mpr ⟨hz,x,keep,cov⟩)⟩⟩

/-- Switch sides. G may now meet the original cut. -/
theorem reverse_side (hp : P7 H) (rows : K.In H) (et : EmptyTriple K)
    (block : Blocks K Z) (f : F ∈ H) (fd : Disjoint F (cut K Z))
    (g : G ∈ H) (gd : Disjoint G (F ∩ side K Z)) :
    Hits H ((F ∩ side K Z) ∪ (nbr K Z (F ∩ side K Z) ∩ G)) := by
  intro J j
  obtain ⟨x,z,hx,hz,cov,hg,hj⟩ := orient et block fd (FocusBridge.seven hp rows f g j)
  have zg := hg.resolve_left fun xg => disjoint_left.mp gd xg hx
  rcases hj with xj|zj
  · exact ⟨x,mem_inter.mpr ⟨xj,mem_union_left _ hx⟩⟩
  exact ⟨z,mem_inter.mpr ⟨zj,mem_union_right _
    (mem_inter.mpr ⟨mem_nbr.mpr ⟨hz,x,hx,cov⟩,zg⟩)⟩⟩

theorem price (hr : Resiste H (T+1))
    (h : ∀ G ∈ H, Disjoint G U → Hits H (U ∪ (V ∩ G))) :
    2*T < 2*U.card + V.card := by
  by_cases a : U.card ≤ T
  · obtain ⟨G,g,sz,small⟩ :=
      Amplitud.prioridad (M := U ∪ V) (N := U) hr subset_union_left
    have gd : Disjoint G U :=
      Disjoint.symm (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
    have c := (lower_of_hits hr (h G g gd)).trans (card_union_le _ _)
    have inc : V ∩ G ⊆ (U ∪ V) ∩ G := inter_subset_inter subset_union_right (Subset.refl _)
    have bound := card_le_card inc
    have := card_union_le U V
    omega
  omega

theorem two_sided (hp : P7 H) (hr : Resiste H (T+1))
    (rows : K.In H) (et : EmptyTriple K) (block : Blocks K Z)
    (f : F ∈ H) (fd : Disjoint F (cut K Z)) :
    let X := F ∩ side K Z
    let N := nbr K Z X
    2*T < 2*X.card + N.card ∧ 2*T < X.card + 2*N.card := by
  constructor
  · exact price hr fun _ g gd => reverse_side hp rows et block f fd g gd
  have p := price (U := nbr K Z (F ∩ side K Z)) (V := F ∩ side K Z) hr (by
    intro G g gd J j
    obtain ⟨x,hx⟩ := forward hp rows et block f fd g gd J j
    obtain ⟨xj,u⟩ := mem_inter.mp hx
    refine ⟨x,mem_inter.mpr ⟨xj,?_⟩⟩
    rcases mem_union.mp u with h|h
    · exact mem_union_right _ h
    exact mem_union_left _ (mono inter_subset_left h))
  simpa only [Nat.add_comm (2*(nbr K Z (F ∩ side K Z)).card)] using p

/-- Arbitrary deletion on the free side, including one chosen before F.
The neighbours are recomputed after the deletion. -/
theorem deletion (hp : P7 H) (hr : Resiste H (T+1))
    (rows : K.In H) (et : EmptyTriple K) (block : Blocks K Z)
    (pay : (cut K Z).card + (side K Z \ U).card ≤ T) :
    2*T < 2*U.card + (nbr K Z U).card ∧ 2*T < U.card + 2*(nbr K Z U).card := by
  obtain ⟨F,f,fd⟩ := hr (cut K Z ∪ (side K Z \ U)) (by have := card_union_le (cut K Z) (side K Z \ U); omega)
  obtain ⟨fz,fu⟩ := disjoint_union_right.mp fd
  have ss : F ∩ side K Z ⊆ U := by
    intro x h
    obtain ⟨xf,ys⟩ := mem_inter.mp h
    exact Classical.byContradiction fun nu => disjoint_left.mp fu xf (mem_sdiff.mpr ⟨ys,nu⟩)
  have c := card_le_card ss
  have n := card_le_card (mono (K:=K) (Z:=Z) ss)
  obtain ⟨a,b⟩ := two_sided hp hr rows et block f fz
  omega

theorem joint (hp : P7 H) (hr : Resiste H (T+1))
    (j : SpreadBridge.Joint H K k T) (f : F ∈ H) (fd : Disjoint F (cut K K.d)) :
    let m := SpreadBridge.reserve k T + (dead K).card
    let X := F ∩ side K K.d
    T + m < 2*X.card ∧ 2*m < X.card := by
  obtain ⟨rows,et,_,_,_,_,pay,_⟩ := j
  obtain ⟨a,b⟩ := two_sided hp hr rows et (fourth K) f fd
  have bound := card_le_card (sub K K.d (F ∩ side K K.d))
  dsimp only
  omega

#print axioms forward
#print axioms reverse_side
#print axioms price
#print axioms two_sided
#print axioms deletion
#print axioms joint
end Partners
