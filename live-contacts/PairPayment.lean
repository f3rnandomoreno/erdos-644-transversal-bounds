import LiveCuts

/-!
Two additional vetoes after deleting the third anchor. No positive
six-position minimum or upper bound for the ambient set is required.
Research directed by Fernando Moreno Ruiz.
-/

namespace PairPayment
open Finset Cobertura CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D F G Z S W : Finset α} {k T : ℕ}

def share (A B F G : Finset α) := F ∩ G ∩ (A ∪ B)

/-- Only the points with an actual partner in Z are charged. -/
def paid (A B Z F G : Finset α) :=
  (share A B F G).filter fun y => ∃ x ∈ Z, (x ∈ A ∨ y ∈ A) ∧ (x ∈ B ∨ y ∈ B)

theorem sub (A B Z F G : Finset α) : paid A B Z F G ⊆ share A B F G := filter_subset _ _

/-- A point on the live side must lie in the two remaining anchors
whenever the first, second and fourth anchors have empty intersection. -/
theorem inside (abd : A ∩ B ∩ D = ∅) :
    side (⟨A,B,C,D⟩ : Frame α) D ⊆ A ∪ B := by
  intro x hx
  obtain ⟨lx,nd⟩ := mem_sdiff.mp hx
  obtain ⟨y,cov⟩ := (live_mem.mp lx).2
  change (x ∈ A ∨ y ∈ A) ∧ (x ∈ B ∨ y ∈ B) ∧ (x ∈ C ∨ y ∈ C) ∧
    (x ∈ D ∨ y ∈ D) at cov
  by_contra no
  have ab := not_or.mp (fun h => no (mem_union.mpr h))
  have yd := cov.2.2.2.resolve_left nd
  have h : y ∈ A ∩ B ∩ D := mem_inter.mpr ⟨mem_inter.mpr
    ⟨cov.1.resolve_left ab.1,cov.2.1.resolve_left ab.2⟩,yd⟩
  rw [abd] at h
  exact notMem_empty _ h

/-- A row C avoiding the overlap and all of D outside Z yields
the first transversal. -/
theorem initial (hp : P7 H)
    (a : A∈H) (b : B∈H) (c : C∈H) (d : D∈H) (f : F∈H) (g : G∈H)
    (abc : A ∩ B ∩ C = ∅) (abd : A ∩ B ∩ D = ∅)
    (block : D ∩ (A ∪ B ∪ C) ⊆ Z) (fz : Disjoint F Z) (gz : Disjoint G Z) :
    Hits H (Z ∪ paid A B Z F G) := by
  let K : Frame α := ⟨A,B,C,D⟩
  have rows : K.In H := ⟨a,b,c,d⟩
  have cz : cut K D ⊆ Z := by
    intro x hx
    obtain ⟨l,xd⟩ := mem_inter.mp hx
    exact block (mem_inter.mpr ⟨xd,(live_mem.mp l).1⟩)
  have hits := transversal hp rows abc (fourth K) f (fz.mono_right cz) g (gz.mono_right cz)
  have ys : F ∩ G ∩ side K D ⊆ paid A B Z F G := by
    intro y hy
    obtain ⟨fg,ys⟩ := mem_inter.mp hy
    obtain ⟨ly,nd⟩ := mem_sdiff.mp ys
    obtain ⟨x,cov⟩ := (live_mem.mp ly).2
    have xd : x ∈ D := cov.2.2.2.resolve_left nd
    have lx : x ∈ live K := endpoint abc cov.flip
    have xz := cz (mem_inter.mpr ⟨lx,xd⟩)
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨fg,inside abd ys⟩,x,xz,cov.1.symm,cov.2.1.symm⟩
  have sub : cut K D ∪ (F ∩ G ∩ side K D) ⊆ Z ∪ paid A B Z F G :=
    union_subset_union cz ys
  intro J j
  obtain ⟨x,hx⟩ := hits J j
  exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,sub (mem_inter.mp hx).2⟩⟩

/-- Partition the fourth row. A first reply can be chosen to avoid S
and every possible partner of S. The other part then gives a transversal
together with P and the still needed part of the shared trace. -/
theorem switch (hp : P7 H) (hr : Resiste H (T+1))
    (a : A∈H) (b : B∈H) (d : D∈H) (f : F∈H) (g : G∈H)
    (abd : A ∩ B ∩ D = ∅)
    (block : D ∩ (A ∪ B) ⊆ Z) (fz : Disjoint F Z) (gz : Disjoint G Z)
    (sz : S ⊆ Z) (cost : S.card + (paid A B Z F G).card ≤ T)
    (left : D ∩ A ⊆ S ∨ paid A B Z F G ∩ B ⊆ W)
    (right : D ∩ B ⊆ S ∨ paid A B Z F G ∩ A ⊆ W) :
    Hits H ((D \ S) ∪ ((A ∩ B) ∪ W)) := by
  let E := paid A B Z F G
  obtain ⟨J,j,no⟩ := hr (S ∪ E) (by have := card_union_le S E; unfold E at *; omega)
  intro L l
  let K : Frame α := ⟨A,B,D,F⟩
  have orient {x y : α} (cov : K.covers x y) (xd : x ∈ D)
      (hg : x ∈ G ∨ y ∈ G) (hj : x ∈ J ∨ y ∈ J) (hl : x ∈ L ∨ y ∈ L) :
      (L ∩ ((D \ S) ∪ ((A ∩ B) ∪ W))).Nonempty := by
    change (x ∈ A ∨ y ∈ A) ∧ (x ∈ B ∨ y ∈ B) ∧ (x ∈ D ∨ y ∈ D) ∧
      (x ∈ F ∨ y ∈ F) at cov
    have ban (xa : x ∈ A) (xb : x ∈ B) : False := by
      have h : x ∈ A ∩ B ∩ D := mem_inter.mpr ⟨mem_inter.mpr ⟨xa,xb⟩,xd⟩
      rw [abd] at h
      exact notMem_empty _ h
    have ye (xz : x ∈ Z) : y ∈ E := by
      have yf := cov.2.2.2.resolve_left (disjoint_left.mp fz.symm xz)
      have yg := hg.resolve_left (disjoint_left.mp gz.symm xz)
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_inter.mpr ⟨yf,yg⟩,mem_union.mpr (by grind)⟩,
        x,xz,cov.1,cov.2.1⟩
    have ns : x ∉ S := by
      intro xs
      exact hj.elim (fun h => disjoint_left.mp no h (mem_union_left _ xs))
        (fun h => disjoint_left.mp no h (mem_union_right _ (ye (sz xs))))
    have target : y ∈ (A ∩ B) ∪ W := by
      by_cases xa : x ∈ A
      · have xa' := mem_inter.mpr ⟨xd,xa⟩
        have ly := left.resolve_left (fun h => ns (h xa'))
        have xz := block (mem_inter.mpr ⟨xd,mem_union_left _ xa⟩)
        exact mem_union_right _ (ly (mem_inter.mpr ⟨ye xz,cov.2.1.resolve_left (ban xa)⟩))
      have ya := cov.1.resolve_left xa
      by_cases xb : x ∈ B
      · have xb' := mem_inter.mpr ⟨xd,xb⟩
        have ry := right.resolve_left (fun h => ns (h xb'))
        have xz := block (mem_inter.mpr ⟨xd,mem_union_right _ xb⟩)
        exact mem_union_right _ (ry (mem_inter.mpr ⟨ye xz,ya⟩))
      exact mem_union_left _ (mem_inter.mpr ⟨ya,cov.2.1.resolve_left xb⟩)
    rcases hl with h|h
    · exact ⟨x,mem_inter.mpr ⟨h,mem_union_left _ (mem_sdiff.mpr ⟨xd,ns⟩)⟩⟩
    exact ⟨y,mem_inter.mpr ⟨h,mem_union_right _ target⟩⟩
  obtain ⟨x,y,cov,hg,hj,hl⟩ := seven hp (show K.In H from ⟨a,b,d,f⟩) g j l
  rcases cov.2.2.1 with xd|yd
  · exact orient cov xd hg hj hl
  exact orient cov.flip yd hg.symm hj.symm hl.symm


/-- The compensating row can be constructed before seeing either
reply. Its existence does not consume any room in their own vetoes. -/
theorem compensate (hr : Resiste H (T+1))
    (zd : Z ⊆ D) (block : D ∩ (A ∪ B) ⊆ Z)
    (room : D.card + (A ∩ B).card ≤ T + Z.card) :
    ∃ C∈H, A ∩ B ∩ C = ∅ ∧ D ∩ (A ∪ B ∪ C) ⊆ Z := by
  obtain ⟨C,c,dis⟩ := hr ((D \ Z) ∪ (A ∩ B)) (by
    have := card_sdiff_add_card_eq_card zd
    have := card_union_le (D \ Z) (A ∩ B)
    omega)
  obtain ⟨dc,pc⟩ := disjoint_union_right.mp dis
  refine ⟨C,c,disjoint_iff_inter_eq_empty.mp pc.symm,?_⟩
  intro x hx
  obtain ⟨xd,h⟩ := mem_inter.mp hx
  rcases mem_union.mp h with ab|xc
  · exact block (mem_inter.mpr ⟨xd,ab⟩)
  exact Classical.byContradiction fun no => disjoint_left.mp dc xc (mem_sdiff.mpr ⟨xd,no⟩)

/-- The specified part L goes in the first veto. The second pays
only for the overlap and those partners not protected by L. -/
theorem price {L : Finset α} (hp : P7 H) (hr : Resiste H (T+1))
    (a : A∈H) (b : B∈H) (d : D∈H) (f : F∈H) (g : G∈H)
    (abd : A ∩ B ∩ D = ∅)
    (zd : Z ⊆ D) (block : D ∩ (A ∪ B) ⊆ Z) (fz : Disjoint F Z) (gz : Disjoint G Z)
    (hit : Hits H (Z ∪ paid A B Z F G))
    (lz : L ⊆ Z) (lim : T + L.card ≤ D.card + (A ∩ B).card)
    (left : D ∩ A ⊆ L ∨ paid A B Z F G ∩ B ⊆ W)
    (right : D ∩ B ⊆ L ∨ paid A B Z F G ∩ A ⊆ W) :
    2*T < D.card + (paid A B Z F G).card + ((A ∩ B) ∪ W).card := by
  have large := (lower_of_hits hr hit).trans (card_union_le _ _)
  have old := card_le_card (show A ∩ B ⊆ (A ∩ B) ∪ W from subset_union_left)
  by_cases pay : L.card + (paid A B Z F G).card ≤ T
  · obtain ⟨S,ls,sz,cs⟩ := exists_subsuperset_card_eq
      (n := T-(paid A B Z F G).card) lz (by omega) (by omega)
    have h := switch hp hr a b d f g abd block fz gz sz (by omega)
      (left.imp_left (fun h => h.trans ls)) (right.imp_left (fun h => h.trans ls))
    have low := (lower_of_hits hr h).trans (card_union_le _ _)
    have rem := card_sdiff_add_card_eq_card (sz.trans zd)
    omega
  omega

/-- This needs only five prescribed positions. No minimum on lists
of six positions is used. It applies also to two identical replies. -/
theorem pair (hp : P7 H) (hr : Resiste H (T+1))
    (a : A∈H) (b : B∈H) (d : D∈H) (f : F∈H) (g : G∈H)
    (abd : A ∩ B ∩ D = ∅)
    (zd : Z ⊆ D) (block : D ∩ (A ∪ B) ⊆ Z) (fz : Disjoint F Z) (gz : Disjoint G Z)
    (tk : T ≤ D.card) (room : D.card + (A ∩ B).card ≤ T + Z.card) :
    Hits H (Z ∪ paid A B Z F G) ∧
    2*T + ((A ∩ B) ∩ paid A B Z F G).card <
      D.card + (A ∩ B).card + 2*(paid A B Z F G).card := by
  obtain ⟨C,c,abc,cz⟩ := compensate hr zd block room
  have hit := initial hp a b c d f g abc abd cz fz gz
  have p := price (L := ∅) (W := paid A B Z F G) hp hr a b d f g abd zd block fz gz hit
    (empty_subset _) (by simp; omega) (.inr inter_subset_left) (.inr inter_subset_left)
  have := card_union_add_card_inter (A ∩ B) (paid A B Z F G)
  exact ⟨hit,by omega⟩

/-- When the D contact of A can be placed in the first veto, the
second need not pay for any partner private to B. -/
theorem one_side (hp : P7 H) (hr : Resiste H (T+1))
    (a : A∈H) (b : B∈H) (d : D∈H) (f : F∈H) (g : G∈H)
    (abd : A ∩ B ∩ D = ∅)
    (zd : Z ⊆ D) (block : D ∩ (A ∪ B) ⊆ Z) (fz : Disjoint F Z) (gz : Disjoint G Z)
    (hit : Hits H (Z ∪ paid A B Z F G))
    (lim : T + (D ∩ A).card ≤ D.card + (A ∩ B).card) :
    2*T < D.card + (A ∩ B).card + (paid A B Z F G).card +
      (paid A B Z F G ∩ (A \ B)).card := by
  have lz : D ∩ A ⊆ Z := (inter_subset_inter (Subset.refl _) subset_union_left).trans block
  have p := price (W := paid A B Z F G ∩ A) hp hr a b d f g abd zd block fz gz hit lz lim
    (.inl (Subset.refl _)) (.inr (Subset.refl _))
  have sub : (A ∩ B) ∪ (paid A B Z F G ∩ A) ⊆
      (A ∩ B) ∪ (paid A B Z F G ∩ (A \ B)) := by
    intro x h
    simp only [mem_union,mem_inter,mem_sdiff] at h ⊢
    grind
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

#print axioms sub
#print axioms inside
#print axioms initial
#print axioms switch
#print axioms compensate
#print axioms price
#print axioms pair
#print axioms one_side
end PairPayment
