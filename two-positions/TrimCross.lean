import TrimFrame

/-!
Three projections for an arbitrary effective cover of a prescribed
frame. At most one distinct reference can avoid a nonempty piece
of U. Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Cobertura CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {s : ℕ} (M : Data α s)
variable {P F G J V Z : Finset α} {K : Frame α}

private theorem budget (vu : V ⊆ M.U) (f : F ∈ M.family) (dis : Disjoint F V) :
    ((M.U \ V) \ F).card + V.card ≤ 9*s ∧
    (M.Base F → ((M.U \ V) \ F).card + V.card ≤ 8*s) := by
  have count := card_sdiff_add_card_eq_card vu
  rw [M.cu] at count
  have split := card_sdiff_add_card_inter (M.U \ V) F
  have eq : (M.U \ V) ∩ F = M.U ∩ F := by
    refine Subset.antisymm (inter_subset_inter sdiff_subset (Subset.refl _)) ?_
    intro x h
    obtain ⟨xu,xf⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨xu,disjoint_left.mp dis xf⟩,xf⟩
  rw [eq] at split
  have big := M.big f
  refine ⟨by omega,?_⟩
  intro b
  rw [inter_eq_right.mpr b.1] at split
  have := b.2
  omega

private theorem close (vu : V ⊆ M.U) (low : 6*s ≤ V.card)
    (wide : 12*s < P.card) (room : 25*s < P.card+2*V.card)
    (f : F∈M.family) (g : G∈M.family) (j : J∈M.family)
    (fd : Disjoint F V) (gd : Disjoint G V) (jd : Disjoint J V) :
    let L := fun R : Finset α => (M.U \ V) \ R
    (V ∪ (L F ∪ L G ∪ L J)).card < P.card := by
  let L := fun R : Finset α => (M.U \ V) \ R
  have pos := M.pos
  have same {R S : Finset α} (r : R∈M.family) (u : S∈M.family)
      (rd : Disjoint R V) (ud : Disjoint S V) (nr : ¬ M.Base R) (nu : ¬ M.Base S) :
      R = S := by
    by_contra ne
    obtain ⟨x,xv⟩ := card_pos.mp (show 0<V.card by omega)
    rcases mem_union.mp ((M.opposite_rows r u ne nr nu).2 (vu xv)) with xr|xs
    · exact disjoint_left.mp rd xr xv
    exact disjoint_left.mp ud xs xv
  have bf : (L F).card + V.card ≤ 9*s ∧ (M.Base F → (L F).card + V.card ≤ 8*s) :=
    M.budget vu f fd
  have bg : (L G).card + V.card ≤ 9*s ∧ (M.Base G → (L G).card + V.card ≤ 8*s) :=
    M.budget vu g gd
  have bj : (L J).card + V.card ≤ 9*s ∧ (M.Base J → (L J).card + V.card ≤ 8*s) :=
    M.budget vu j jd
  have cost := card_union_le V (L F ∪ L G ∪ L J)
  have pay := card_union_le (L F ∪ L G) (L J)
  have pair := card_union_le (L F) (L G)
  change (V ∪ (L F ∪ L G ∪ L J)).card < P.card
  by_cases fg : F = G
  · rw [← fg,union_idempotent]
    have := card_union_le V (L F ∪ L J)
    have := card_union_le (L F) (L J)
    omega
  by_cases fj : F = J
  · have eq : L F ∪ L G ∪ L J = L F ∪ L G := union_eq_left.mpr
      (by rw [← fj]; exact subset_union_left)
    rw [eq] at cost ⊢
    omega
  by_cases gj : G = J
  · have eq : L F ∪ L G ∪ L J = L F ∪ L G := union_eq_left.mpr
      (by rw [← gj]; exact subset_union_right)
    rw [eq] at cost ⊢
    omega
  by_cases nf : M.Base F
  · by_cases ng : M.Base G
    · have := bf.2 nf
      have := bg.2 ng
      omega
    have := bf.2 nf
    have := bj.2 (Classical.byContradiction fun nj => gj (same g j gd jd ng nj))
    omega
  have := bg.2 (Classical.byContradiction fun ng => fg (same f g fd gd nf ng))
  have := bj.2 (Classical.byContradiction fun nj => fj (same f j fd jd nf nj))
  omega

theorem crossing {H : Set (Finset α)} (sub : H ⊆ M.family)
    (supp : LiveMass.Support K M.U P) (wide : 12*s < P.card)
    (price : 6*s ≤ (M.U ∩ cut K Z).card ∧ 25*s < P.card + 2*(M.U ∩ cut K Z).card) :
    Cross (proj H K Z) (proj H K Z) (proj H K Z) := by
  rintro _ ⟨F,f,fd,rfl⟩ _ ⟨G,g,gd,rfl⟩ _ ⟨J,j,jd,rfl⟩
  let V := M.U ∩ cut K Z
  let L := fun R : Finset α => (M.U \ V) \ R
  have bill := M.close inter_subset_left price.1 wide price.2 (sub f) (sub g) (sub j)
    (fd.mono_right inter_subset_right) (gd.mono_right inter_subset_right)
    (jd.mono_right inter_subset_right)
  obtain ⟨x,xp,nx⟩ := exists_mem_notMem_of_card_lt_card bill
  change x ∉ V ∪ (L F ∪ L G ∪ L J) at nx
  have xu := supp.inside xp
  have xl := supp.alive xp
  have nv : x ∉ V := fun xv => nx (mem_union_left _ xv)
  have side' : x ∈ side K Z := mem_sdiff.mpr ⟨xl,fun xz => nv
    (mem_inter.mpr ⟨xu,mem_inter.mpr ⟨xl,xz⟩⟩)⟩
  have hit {R : Finset α} (h : L R ⊆ L F ∪ L G ∪ L J) : x ∈ R ∩ side K Z := by
    refine mem_inter.mpr ⟨?_,side'⟩
    by_contra nr
    exact nx (mem_union_right _ (h (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xu,nv⟩,nr⟩)))
  exact ⟨x,hit (subset_union_left.trans subset_union_left),
    hit (subset_union_right.trans subset_union_left),hit subset_union_right⟩

#print axioms crossing
end PairBarrier.Data
