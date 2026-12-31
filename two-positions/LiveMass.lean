import Partners

/-!
A sufficient condition for the two-reply transversal, using the
number of points missed in a single finite set. No seven-row
hypothesis is made. Research directed by Fernando Moreno Ruiz.
-/
namespace LiveMass
open Finset CrossTraces FocusBridge Partners
variable {α : Type*} [DecidableEq α] {K : Frame α} {U P F G J : Finset α}
variable {t : ℕ}

def double (K : Frame α) (x : α) : Prop :=
  (x ∈ K.a ∧ x ∈ K.b) ∨ (x ∈ K.a ∧ x ∈ K.c) ∨ (x ∈ K.b ∧ x ∈ K.c)

structure Support (K : Frame α) (U P : Finset α) : Prop where
  inside : P ⊆ U
  alive : P ⊆ live K
  twice : ∀ x ∈ P, double K x

def misses (K : Frame α) (U F G : Finset α) :=
  ((U \ K.d) \ F) ∪ ((U \ K.d) \ G)

noncomputable def target (K : Frame α) (F G : Finset α) :=
  let W := F ∩ G ∩ side K K.d
  W ∪ nbr K K.d W

/-- Two points in at least two of the first three rows which fail
to cover K together must miss the same initial row, if one is in D. -/
private theorem escape {w z : α} (tw : double K w) (tz : double K z)
    (zd : z ∈ K.d) (no : ¬ K.covers w z)
    (a : t ≤ (U ∩ K.a).card) (b : t ≤ (U ∩ K.b).card) (c : t ≤ (U ∩ K.c).card) :
    ∃ R : Finset α, t ≤ (U ∩ R).card ∧
      (∀ x ∈ R, K.covers x z) ∧ (∀ x ∈ R, x ∈ K.d → K.covers w x) := by
  unfold Frame.covers at no
  unfold double at tw tz
  by_cases e : w ∈ K.a ∨ z ∈ K.a
  · by_cases f : w ∈ K.b ∨ z ∈ K.b
    · refine ⟨K.c,c,?_,?_⟩ <;> unfold Frame.covers <;> grind
    refine ⟨K.b,b,?_,?_⟩ <;> unfold Frame.covers <;> grind
  refine ⟨K.a,a,?_,?_⟩ <;> unfold Frame.covers <;> grind

/-- A missing partner in D forces almost all of the corresponding
initial row into the partner set. -/
theorem alternative (et : EmptyTriple K) (s : Support K U P)
    (a : t ≤ (U ∩ K.a).card) (b : t ≤ (U ∩ K.b).card) (c : t ≤ (U ∩ K.c).card)
    (room : (misses K U F G).card < (P \ K.d).card) :
    P.card ≤ (U ∩ target K F G).card + (misses K U F G).card ∨
    (P \ K.d).card + t ≤ (U ∩ target K F G).card + 2*(misses K U F G).card := by
  let L := misses K U F G
  let W := F ∩ G ∩ side K K.d
  let N := nbr K K.d W
  let V := (P \ K.d) \ L
  change L.card < (P \ K.d).card at room
  change P.card ≤ (U ∩ (W ∪ N)).card + L.card ∨
    (P \ K.d).card + t ≤ (U ∩ (W ∪ N)).card + 2*L.card
  have vu : V ⊆ U := (sdiff_subset.trans sdiff_subset).trans s.inside
  have vw : V ⊆ W := by
    intro x h
    obtain ⟨xp,nl⟩ := mem_sdiff.mp h
    obtain ⟨p,nd⟩ := mem_sdiff.mp xp
    have ux := mem_sdiff.mpr ⟨s.inside p,nd⟩
    have f : x ∈ F := Classical.byContradiction fun nf =>
      nl (mem_union_left _ (mem_sdiff.mpr ⟨ux,nf⟩))
    have g : x ∈ G := Classical.byContradiction fun ng =>
      nl (mem_union_right _ (mem_sdiff.mpr ⟨ux,ng⟩))
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨f,g⟩,mem_sdiff.mpr ⟨s.alive p,nd⟩⟩
  have sz : (P \ K.d).card ≤ V.card + L.card := by
    have := card_sdiff_add_card_inter (P \ K.d) L
    have := card_le_card (show (P \ K.d) ∩ L ⊆ L from inter_subset_right)
    unfold V
    omega
  have add (R : Finset α) (ru : R ⊆ U) (rd : R ⊆ K.d) (rn : R ⊆ N) :
      V.card + R.card ≤ (U ∩ (W ∪ N)).card := by
    have dis : Disjoint V R := (sdiff_disjoint.mono_left sdiff_subset).mono_right rd
    have sub : V ∪ R ⊆ U ∩ (W ∪ N) :=
      subset_inter (union_subset vu ru) (union_subset_union vw rn)
    have val := card_le_card sub
    rw [card_union_of_disjoint dis] at val
    exact val
  by_cases all : P ∩ K.d ⊆ N
  · have extra := add (P ∩ K.d) (inter_subset_left.trans s.inside) inter_subset_right all
    have := card_sdiff_add_card_inter P K.d
    exact .inl (by omega)
  obtain ⟨z,hz,nz⟩ := not_subset.mp all
  obtain ⟨zp,zd⟩ := mem_inter.mp hz
  have zc : z ∈ cut K K.d := mem_inter.mpr ⟨s.alive zp,zd⟩
  have fail {x : α} (xw : x ∈ W) (cov : K.covers x z) : False :=
    nz (mem_nbr.mpr ⟨zc,x,xw,cov⟩)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < V.card by omega)
  have wp := (mem_sdiff.mp (mem_sdiff.mp hw).1).1
  obtain ⟨R,rt,rz,wr⟩ := escape (s.twice w wp) (s.twice z zp) zd (fail (vw hw)) a b c
  have lost : (U ∩ R) \ K.d ⊆ L := by
    intro x h
    obtain ⟨ur,nd⟩ := mem_sdiff.mp h
    obtain ⟨xu,xr⟩ := mem_inter.mp ur
    have ux := mem_sdiff.mpr ⟨xu,nd⟩
    by_cases xf : x ∈ F
    · by_cases xg : x ∈ G
      · have cov := rz x xr
        exact (fail (mem_inter.mpr ⟨mem_inter.mpr ⟨xf,xg⟩,
          mem_sdiff.mpr ⟨endpoint et cov,nd⟩⟩) cov).elim
      exact mem_union_right _ (mem_sdiff.mpr ⟨ux,xg⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨ux,xf⟩)
  have keep : U ∩ R ∩ K.d ⊆ N := by
    intro x h
    obtain ⟨xr,xd⟩ := mem_inter.mp h
    have cov := wr x (mem_inter.mp xr).2 xd
    exact mem_nbr.mpr ⟨mem_inter.mpr ⟨endpoint et cov.flip,xd⟩,w,vw hw,cov⟩
  have extra := add _ (inter_subset_left.trans inter_subset_left) inter_subset_right keep
  have := card_le_card lost
  have := card_sdiff_add_card_inter (U ∩ R) K.d
  exact .inr (by omega)

/-- A finite support test that also covers rows not wholly inside U. -/
theorem forces {H : Set (Finset α)} {s : ℕ} (et : EmptyTriple K) (supp : Support K U P)
    (rows : K.In H) (cu : U.card = 18*s) (big : ∀ R ∈ H, 9*s ≤ (U ∩ R).card)
    (full : 12*s < P.card) (out : 6*s < (P \ K.d).card)
    (low : (misses K U F G).card ≤ 3*s) :
    Hits H (target K F G) := by
  obtain ⟨a,b,c,_⟩ := rows
  have choice := alternative et supp (big _ a) (big _ b) (big _ c) (F:=F) (G:=G) (by omega)
  intro J j
  have large := big J j
  have inc : (U ∩ J) ∪ (U ∩ target K F G) ⊆ U :=
    union_subset inter_subset_left inter_subset_left
  have size := card_le_card inc
  have := card_union_add_card_inter (U ∩ J) (U ∩ target K F G)
  have pos : ((U ∩ J) ∩ (U ∩ target K F G)).Nonempty := card_pos.mp (by omega)
  exact pos.mono (inter_subset_inter inter_subset_right inter_subset_right)

#print axioms alternative
#print axioms forces
end LiveMass
