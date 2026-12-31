import Spreading

/-!
A strict union bound in the interior contact interval.
Fernando Moreno Ruiz, project lead. This uses the colouring and parity
obstruction already proved in Spreading.
-/

namespace StrictTriple
open Finset Cobertura Spreading
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {T k : ℕ} {F G W X Y Z : Finset α} {x : α}

/-- The first class has even size. A private point in the last class
can make both of the other classes odd, contradicting the forced inclusion. -/
private theorem impossible (hp : P7 H) (hr : Resiste H (T+1))
    (w : W ∈ H) (f : F ∈ H) (g : G ∈ H) (col : Colours W F G X Y Z)
    (size : X.card + Y.card + Z.card = 2*T) (ev : X.card%2 = 0)
    (xz : x ∈ Z) (ny : x ∉ Y) (nf : x ∉ F) : False := by
  obtain ⟨sub,dx,dy,dz⟩ := col
  have ng := disjoint_left.mp dz xz
  by_cases odd : Z.card%2=1
  · have c : Colours G F W Z Y X := by
      refine ⟨?_,dz,dy,dx⟩
      intro a ha
      have := @sub a
      simp only [mem_union] at ha this ⊢
      grind
    exact nf (odd_forces hp hr g f w c (by omega) odd (by omega) xz)
  have c : Colours F G W (insert x Y) (Z.erase x) X := by
    refine ⟨?_,?_,dz.mono_left (erase_subset _ _),dx⟩
    · intro a ha
      have := @sub a
      simp only [mem_union,mem_insert,mem_erase] at ha this ⊢
      grind
    · simp only [disjoint_left,mem_insert] at dy ⊢
      grind
  have u := card_insert_of_notMem ny
  have z := card_erase_add_one xz
  exact ng (odd_forces hp hr f g w c (by omega) (by omega) (by omega)
    (mem_insert_self _ _))

/-- With equality, a private point in each of two rows allows arbitrary
parity choices in the colouring argument. -/
private theorem escape (hp : P7 H) (hr : Resiste H (T+1))
    (f : F ∈ H) (g : G ∈ H) (w : W ∈ H) (dw : Disjoint W (F ∩ G))
    (pairs : (F ∪ G ∪ W).card = 2*T →
      (W \ (F ∪ G)).Nonempty ∧ ∃ y ∈ (F ∪ G) \ W, y ∉ F ∩ G) :
    2*T < (F ∪ G ∪ W).card := by
  let X := (F ∪ G) \ W
  let Y := W ∩ G
  let Z := W \ G
  have col : Colours W F G X Y Z := by
    refine ⟨?_,sdiff_disjoint,?_,sdiff_disjoint⟩
    · intro z hz
      simp only [X,Y,Z,mem_union,mem_inter,mem_sdiff] at hz ⊢
      grind
    · refine disjoint_left.mpr ?_
      intro z hz zf
      obtain ⟨zw,zg⟩ := mem_inter.mp hz
      exact disjoint_left.mp dw zw (mem_inter.mpr ⟨zf,zg⟩)
  have sz : X.card + Y.card + Z.card = (F ∪ G ∪ W).card := by
    have e := card_sdiff_add_card (F ∪ G) W
    have b := card_sdiff_add_card_inter W G
    unfold X Y Z
    omega
  by_contra! h
  have eq : X.card + Y.card + Z.card = 2*T := by
    by_contra ne
    exact four_vetoes hp hr w f g col (.inl (by omega))
  obtain ⟨ex,other⟩ := pairs (by omega)
  obtain ⟨x,hx⟩ := ex
  obtain ⟨xw,no⟩ := mem_sdiff.mp hx
  have nx := not_or.mp (fun h => no (mem_union.mpr h))
  have xz : x ∈ Z := mem_sdiff.mpr ⟨xw,nx.2⟩
  have ny : x ∉ Y := fun h => nx.2 (mem_inter.mp h).2
  by_cases even : X.card%2=0
  · exact impossible hp hr w f g col eq even xz ny nx.1
  obtain ⟨y,yx,yn⟩ := other
  change y ∈ X at yx
  have yw : y ∉ W := (mem_sdiff.mp yx).2
  have xy : x ≠ y := by rintro rfl; contradiction
  have ce := card_erase_of_mem yx
  obtain ⟨sub,dx,dy,dz⟩ := col
  by_cases yf : y ∈ F
  · have yg : y ∉ G := fun h => yn (mem_inter.mpr ⟨yf,h⟩)
    have ins := card_insert_of_notMem (show y ∉ Z from fun h => yw (mem_sdiff.mp h).1)
    have c : Colours W F G (X.erase y) Y (insert y Z) := by
      refine ⟨?_,dx.mono_left (erase_subset _ _),dy,?_⟩
      · intro a ha
        have := sub ha
        simp only [mem_union,mem_insert,mem_erase] at this ⊢
        grind
      · simp only [disjoint_left,mem_insert] at dz ⊢
        grind
    exact impossible hp hr w f g c (by omega) (by omega) (mem_insert_of_mem xz) ny nx.1
  have ins := card_insert_of_notMem (show y ∉ Y from fun h => yw (mem_inter.mp h).1)
  have c : Colours W F G (X.erase y) (insert y Y) Z := by
    refine ⟨?_,dx.mono_left (erase_subset _ _),?_,dz⟩
    · intro a ha
      have := sub ha
      simp only [mem_union,mem_insert,mem_erase] at this ⊢
      grind
    · simp only [disjoint_left,mem_insert] at dy ⊢
      grind
  exact impossible hp hr w f g c (by omega) (by omega) xz (by simp [xy,ny]) nx.1

/-- If the common intersection is empty and one pair meets strictly
between 2(k-T) and 2T-k times, the four-veto bound is strict. -/
theorem interior (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (f : F ∈ H) (g : G ∈ H) (w : W ∈ H) (dw : Disjoint W (F ∩ G))
    (lo : 2*k < 2*T + (F ∩ G).card) (hi : k+(F ∩ G).card < 2*T) :
    2*T < (F ∪ G ∪ W).card := by
  apply escape hp hr f g w dw
  intro eq
  let X := (F ∪ G) \ W
  have ka := un F f
  have kb := un G g
  have kc := un W w
  have count := card_union_add_card_inter F G
  have ex : (W \ (F ∪ G)).Nonempty := by
    rw [← card_pos]
    have := card_sdiff_add_card W (F ∪ G)
    rw [union_comm W] at this
    omega
  refine ⟨ex,?_⟩
  by_contra! neg
  have v := card_le_card (show X ⊆ F ∩ G from neg)
  have size := card_sdiff_add_card (F ∪ G) W
  unfold X at v
  omega

/-- Two private points in distinct rows make the union bound strict.
No uniformity is needed. -/
theorem two_private (hp : P7 H) (hr : Resiste H (T+1))
    (f : F ∈ H) (g : G ∈ H) (w : W ∈ H) (dw : Disjoint W (F ∩ G))
    (pf : (F \ (G ∪ W)).Nonempty) (pg : (G \ (F ∪ W)).Nonempty) :
    2*T < (F ∪ G ∪ W).card := by
  have df : Disjoint F (G ∩ W) := by
    refine disjoint_left.mpr ?_
    intro z zf zgw
    obtain ⟨zg,zw⟩ := mem_inter.mp zgw
    exact disjoint_left.mp dw zw (mem_inter.mpr ⟨zf,zg⟩)
  rw [union_assoc,union_comm F]
  apply escape hp hr g w f df
  intro _
  obtain ⟨y,hy⟩ := pg
  obtain ⟨yg,yn⟩ := mem_sdiff.mp hy
  exact ⟨pf,y,mem_sdiff.mpr ⟨mem_union_left _ yg,fun h => yn (mem_union_left _ h)⟩,
    fun h => yn (mem_union_right _ (mem_inter.mp h).2)⟩

/-- Spend two units on exclusive points to ensure two private points even
at the boundary where the third row has no private point. -/
theorem boundary (J : Finset α) (hp : P7 H) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (f : F ∈ H) (g : G ∈ H)
    (small : (F ∩ G).card < k) (budget : (F ∩ G).card + J.card + 2 ≤ T) :
    ∃ W ∈ H, Disjoint W (F ∩ G) ∧ Disjoint W J ∧ 2*T < (F ∪ G ∪ W).card := by
  have pf : (F \ G).Nonempty := by
    rw [← card_pos]
    have := card_sdiff_add_card_inter F G
    rw [un F f] at this
    omega
  have pg : (G \ F).Nonempty := by
    rw [← card_pos]
    have := card_sdiff_add_card_inter G F
    rw [un G g,inter_comm] at this
    omega
  obtain ⟨x,xp⟩ := pf
  obtain ⟨y,yp⟩ := pg
  obtain ⟨xf,ng⟩ := mem_sdiff.mp xp
  obtain ⟨yg,nf⟩ := mem_sdiff.mp yp
  obtain ⟨W,w,dis⟩ := hr (insert x (insert y ((F ∩ G) ∪ J))) (by
    have := card_union_le (F ∩ G) J
    have := card_insert_le y ((F ∩ G) ∪ J)
    have := card_insert_le x (insert y ((F ∩ G) ∪ J))
    omega)
  simp only [disjoint_insert_right,disjoint_union_right] at dis
  obtain ⟨nx,ny,dw,dj⟩ := dis
  exact ⟨W,w,dw,dj,two_private hp hr f g w dw
    ⟨x,mem_sdiff.mpr ⟨xf,fun h => (mem_union.mp h).elim ng nx⟩⟩
    ⟨y,mem_sdiff.mpr ⟨yg,fun h => (mem_union.mp h).elim nf ny⟩⟩⟩

#print axioms interior
#print axioms two_private
#print axioms boundary
end StrictTriple
