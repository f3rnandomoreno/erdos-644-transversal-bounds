import Layer

namespace Slack
open Seis Cobertura Layer Finset
variable {α : Type*} [DecidableEq α] {R : Lista α} {i j : Idx} {x y : α}
variable {H : Set (Finset α)} {k T d l r : ℕ}

def BestSix (H : Set (Finset α)) (R : Lista α) : Prop :=
  Minima H R ∧ ∀ S, Corta H S → (quad S).card = (quad R).card →
    (pairs (base R) R).card ≤ (pairs (base S) S).card

def J (R : Lista α) (i : Idx) := (act R).erase i
def D (R : Lista α) (i : Idx) := altos R \ R i
def deg (R : Lista α) (i : Idx) (x : α) := (J R i ∩ occ R x).card
def band (R : Lista α) (i : Idx) (n : ℕ) :=
  (base R \ R i).filter (fun x => deg R i x = n)
def X (R : Lista α) (i : Idx) := band R i 3
def L (R : Lista α) (i : Idx) := band R i 2
def W (R : Lista α) (i : Idx) := (D R i).filter fun x => inact R ⊆ occ R x
def Near (R : Lista α) (i : Idx) (x y : α) := ∀ j, j ≠ i → x ∈ R j ∨ y ∈ R j

noncomputable def prefixPairs (R : Lista α) (i : Idx) : Finset (α × α) := by
  classical
  exact (base R ×ˢ base R).filter fun p => Near R i p.1 p.2
noncomputable def nbr (R : Lista α) (i : Idx) (x : α) : Finset α := by
  classical
  exact (base R \ R i).filter (Near R i x)

theorem quad_support (four : (act R).card = 4) (hx : x ∈ quad R) :
    occ R x = act R :=
  eq_of_subset_of_card_le (incluye hx) (by rw [es_quad.mp hx, four])

theorem quad_in (four : (act R).card = 4) (ai : i ∈ act R) : quad R ⊆ R i :=
  fun _ hx => mem_occ.mp (by rwa [quad_support four hx])

theorem jcard (four : (act R).card = 4) (ai : i ∈ act R) : (J R i).card = 3 := by
  rw [J,card_erase_of_mem ai,four]

theorem splitOcc (nx : x ∉ R i) :
    deg R i x + (inact R ∩ occ R x).card = (occ R x).card := by
  have dis : Disjoint (J R i ∩ occ R x) (inact R ∩ occ R x) := by
    refine disjoint_left.mpr ?_
    intro z f g
    exact (mem_sdiff.mp (mem_inter.mp g).1).2 (mem_erase.mp (mem_inter.mp f).1).2
  have eq : J R i ∩ occ R x ∪ (inact R ∩ occ R x) = occ R x := by
    ext z
    by_cases hz : z ∈ act R
    · by_cases zz : z = i
      · subst z; simp [nx]
      · simp [J,hz,zz]
    · simp [J,inact,hz]
  unfold deg
  rw [← card_union_of_disjoint dis,eq]

theorem xmax (four : (act R).card = 4) (ai : i ∈ act R) (hx : x ∈ X R i) :
    J R i ⊆ occ R x := by
  have f : (J R i ∩ occ R x).card = 3 := (mem_filter.mp hx).2
  have eq := eq_of_subset_of_card_le (inter_subset_left (s₁:=J R i) (s₂:=occ R x))
    (by rw [f,jcard four ai])
  exact eq ▸ (inter_subset_right (s₁:=J R i) (s₂:=occ R x))

theorem xsub : X R i ⊆ D R i := by
  intro z h
  obtain ⟨nm,dc⟩ := mem_filter.mp h
  have de : (J R i ∩ occ R z).card = 3 := dc
  have c := card_le_card (inter_subset_right (s₁:=J R i) (s₂:=occ R z))
  exact mem_sdiff.mpr ⟨es_alto.mpr (by omega),(mem_sdiff.mp nm).2⟩

theorem charge (four : (act R).card = 4) (ai : i ∈ act R)
    (un : ∀ i, (R i).card = k) :
    3*(quad R).card + (D R i).card + 2*(X R i).card + (L R i).card ≤ 3*k := by
  have ic : (inact R).card = 2 := by have := seis_act R; omega
  have loc (z : α) : 3*(if z ∈ quad R then 1 else 0) + (if z ∈ D R i then 1 else 0)
      + 2*(if z ∈ X R i then 1 else 0) + (if z ∈ L R i then 1 else 0)
        ≤ (J R i ∩ occ R z).card := by
    by_cases qz : z ∈ quad R
    · have h := quad_in four ai qz
      have inc : J R i ⊆ occ R z := by rw [quad_support four qz];exact erase_subset _ _
      simp [qz,X,L,band,D,h,inter_eq_left.mpr inc,jcard four ai]
    have v (h : z ∈ D R i) : 1 ≤ deg R i z := by
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      have s := splitOcc b
      have g := es_alto.mp a
      have u := card_le_card (inter_subset_left (s₁:=inact R) (s₂:=occ R z))
      omega
    have vx (h : z ∈ X R i) : deg R i z = 3 := (mem_filter.mp h).2
    have vl (h : z ∈ L R i) : deg R i z = 2 := (mem_filter.mp h).2
    change _ ≤ deg R i z
    simp only [qz, ↓reduceIte]
    split_ifs <;> grind
  have s := sum_le_sum (s:=base R) fun z _ => loc z
  have sub (S : Finset α) (h : S ⊆ base R) :
      ∑ z ∈ base R, (if z ∈ S then 1 else 0 : ℕ) = S.card := by
    rw [← card_filter]
    congr 1
    ext z;rw [mem_filter]; exact ⟨And.right,fun a => ⟨h a,a⟩⟩
  have dx : D R i ⊆ base R := sdiff_subset.trans (filter_subset _ _)
  have lb : L R i ⊆ base R := (filter_subset _ _).trans sdiff_subset
  simp only [sum_add_distrib,← mul_sum] at s
  rw [sub (quad R) (filter_subset _ _),sub _ dx,sub _ (xsub.trans dx),
      sub _ lb,incidencias un,jcard four ai] at s
  exact s

theorem leaves (four : (act R).card = 4) (ai : i ∈ act R) :
    (D R i).card ≤ (W R i).card + (X R i).card + (L R i).card := by
  have ic : (inact R).card = 2 := by have := seis_act R; omega
  have inc : D R i ⊆ W R i ∪ X R i ∪ L R i := by
    intro z hz
    obtain ⟨a,b⟩ := mem_sdiff.mp hz
    have c := es_alto.mp a
    have s := splitOcc b
    have m : deg R i z ≤ 3 := (card_le_card inter_subset_left).trans (jcard four ai).le
    have sub : z ∈ base R \ R i := mem_sdiff.mpr ⟨en_base (by omega),b⟩
    by_cases dx : deg R i z = 3
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨sub,dx⟩))
    by_cases dl : deg R i z = 2
    · exact mem_union_right _ (mem_filter.mpr ⟨sub,dl⟩)
    have eq := eq_of_subset_of_card_le (inter_subset_left (s₁:=inact R) (s₂:=occ R z))
      (by omega)
    have sub' : inact R ⊆ occ R z := by
      rw [← eq];exact inter_subset_right
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz,sub'⟩))
  exact (card_le_card inc).trans (tresCard _ _ _)

theorem xNbr (four : (act R).card = 4) (ai : i ∈ act R) (ok : Corta H R)
    (budget : (pago R).card ≤ (quad R).card+r) (hx : x ∈ X R i) :
    (nbr R i x).card + (X R i).card ≤ (D R i).card + r := by
  classical
  have xc : deg R i x = 3 := (mem_filter.mp hx).2
  have nx := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have sx := splitOcc nx
  have ic : (inact R).card = 2 := by have := seis_act R; omega
  have ox : (occ R x).card ≤ 3 := by
    have := ok.2 x
    have f : (occ R x).card ≠ 4 := fun g => nx (quad_in four ai (es_quad.mpr g))
    omega
  have empty : inact R ∩ occ R x = ∅ := card_eq_zero.mp (by omega)
  have incl : nbr R i x ⊆ (D R i \ X R i) ∪ (pago R \ quad R) := by
    intro z h
    obtain ⟨nm,p⟩ := mem_filter.mp h
    have nz := (mem_sdiff.mp nm).2
    have sz := splitOcc nz
    have full : inact R ⊆ occ R z := by
      intro a ha
      have ne : a ≠ i := fun e => (mem_sdiff.mp ha).2 (e.symm ▸ ai)
      have m (f : x ∈ R a) := mem_inter.mpr ⟨ha,mem_occ.mpr f⟩
      exact mem_occ.mpr ((p a ne).resolve_left fun f => notMem_empty _ (empty ▸ m f))
    rw [inter_eq_left.mpr full] at sz
    have uz := ok.2 z
    by_cases g : 3 ≤ (occ R z).card
    · have notx (f : z ∈ X R i) : False := by
        have dc : deg R i z = 3 := (mem_filter.mp f).2
        omega
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨es_alto.mpr g,nz⟩,notx⟩)
    obtain ⟨a,aq,_⟩ := mem_biUnion.mp ai
    have pair : Par R z a := by
      intro j
      by_cases ji : j ∈ act R
      · exact .inr (quad_in four ji aq)
      exact .inl (mem_occ.mp (full (mem_sdiff.mpr ⟨mem_univ _,ji⟩)))
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨paga.mpr (.inr ⟨by omega,a,pair⟩),fun hq => nz (quad_in four ai hq)⟩)
  have sub : quad R ⊆ pago R := fun _ h => paga.mpr (.inl (es_quad.mp h))
  have c := (card_le_card incl).trans (card_union_le _ _)
  have u := card_sdiff_add_card_eq_card sub
  have v := card_sdiff_add_card_eq_card (xsub (R:=R) (i:=i))
  omega

theorem lNbr (four : (act R).card = 4) (ai : i ∈ act R) (ok : Corta H R)
    (un : ∀ i, (R i).card = k) (hx : x ∈ L R i) :
    (nbr R i x).card + (quad R).card + (X R i).card ≤ k := by
  classical
  have d2 : (J R i ∩ occ R x).card = 2 := (mem_filter.mp hx).2
  have nf : ¬J R i ⊆ occ R x := by
    intro sub
    rw [inter_eq_left.mpr sub,jcard four ai] at d2
    contradiction
  obtain ⟨a,aj,ao⟩ := not_subset.mp nf
  have aj' := mem_erase.mp aj
  have sub : nbr R i x ∪ quad R ∪ X R i ⊆ R a := by
    refine union_subset (union_subset ?_ (quad_in four aj'.2)) ?_
    · intro z hz
      have p : Near R i x z := (mem_filter.mp hz).2
      exact (p a aj'.1).resolve_left (fun f => ao (mem_occ.mpr f))
    · exact fun _ f => mem_occ.mp (xmax four ai f aj)
  have d1 : Disjoint (nbr R i x) (quad R) := disjoint_left.mpr fun _ h q =>
    (mem_sdiff.mp (mem_filter.mp h).1).2 (quad_in four ai q)
  have d2' : Disjoint (quad R) (X R i) := disjoint_left.mpr fun _ q h =>
    (mem_sdiff.mp (mem_filter.mp h).1).2 (quad_in four ai q)
  -- A neighbour in X cannot cover both inactive positions with x if x
  -- misses one of them. A point of L has at most one inactive occurrence.
  have d3 : Disjoint (nbr R i x) (X R i) := by
    refine disjoint_left.mpr ?_
    intro z h g
    have p : Near R i x z := (mem_filter.mp h).2
    have nx := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have nz := (mem_sdiff.mp (mem_filter.mp g).1).2
    have sx := splitOcc nx
    have sz := splitOcc nz
    have uz : deg R i z = 3 := (mem_filter.mp g).2
    have dx : deg R i x = 2 := d2
    have ex : (occ R x).card ≠ 4 := fun e => nx (quad_in four ai (es_quad.mpr e))
    have ez : (occ R z).card ≠ 4 := fun e => nz (quad_in four ai (es_quad.mpr e))
    have both : inact R ⊆ (inact R ∩ occ R x) ∪ (inact R ∩ occ R z) := by
      intro a ha
      have ne : a ≠ i := fun e => (mem_sdiff.mp ha).2 (e.symm ▸ ai)
      rcases p a ne with f|f
      · exact mem_union_left _ (mem_inter.mpr ⟨ha,mem_occ.mpr f⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨ha,mem_occ.mpr f⟩)
    have c := (card_le_card both).trans (card_union_le _ _)
    have sc := seis_act R
    have ux := ok.2 x
    have uz' := ok.2 z
    omega
  have c := card_le_card sub
  rwa [card_union_of_disjoint (disjoint_union_left.mpr ⟨d3,d2'⟩),
      card_union_of_disjoint d1,un] at c

noncomputable def arrows (R : Lista α) (i : Idx) (S : Finset α) :=
  S.biUnion fun z => {z} ×ˢ nbr R i z

theorem arrow_bound {S : Finset α} {n : ℕ} (h : ∀ x ∈ S, (nbr R i x).card ≤ n) :
    (arrows R i S).card ≤ S.card*n := by
  have f := sum_le_sum (s:=S) (fun z hz =>
    show ({z} ×ˢ nbr R i z).card ≤ n by simpa only [card_product,card_singleton,one_mul] using h z hz)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at f
  exact card_biUnion_le.trans f

theorem oriented (four : (act R).card = 4) (ai : i ∈ act R)
    (xn : x ∈ base R \ R i) (yn : y ∈ base R \ R i) (p : Near R i x y) :
    (x,y) ∈ arrows R i (X R i) ∪ arrows R i (L R i) ∨
    (y,x) ∈ arrows R i (X R i) ∪ arrows R i (L R i) := by
  classical
  have supply {z t : α} (zn : z ∈ base R \ R i) (tn : t ∈ base R \ R i)
      (pair : Near R i z t) (h : 2 ≤ deg R i z) :
      (z,t) ∈ arrows R i (X R i) ∪ arrows R i (L R i) := by
    have cap : deg R i z ≤ 3 := (card_le_card inter_subset_left).trans (jcard four ai).le
    have a (S : Finset α) (v : z ∈ S) : (z,t) ∈ arrows R i S := by
      exact mem_biUnion.mpr ⟨z,v,mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨tn,pair⟩⟩⟩
    rcases (show deg R i z = 3 ∨ deg R i z = 2 by omega) with u|u
    · exact mem_union_left _ (a _ (mem_filter.mpr ⟨zn,u⟩))
    · exact mem_union_right _ (a _ (mem_filter.mpr ⟨zn,u⟩))
  have sub : J R i ⊆ (J R i ∩ occ R x) ∪ (J R i ∩ occ R y) := by
    intro a ha
    rcases p a (mem_erase.mp ha).1 with u|u
    · exact mem_union_left _ (mem_inter.mpr ⟨ha,mem_occ.mpr u⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨ha,mem_occ.mpr u⟩)
  have size : 3 ≤ deg R i x + deg R i y := by
    have c := (card_le_card sub).trans (card_union_le _ _)
    rwa [jcard four ai] at c
  by_cases g : 2 ≤ deg R i x
  · exact .inl (supply xn yn p g)
  exact .inr (supply yn xn (fun a h => (p a h).symm) (by omega))

theorem excess (four : (act R).card = 4) (ai : i ∈ act R)
    {u v : ℕ} (a : ∀ x ∈ X R i, (nbr R i x).card ≤ u)
    (b : ∀ x ∈ L R i, (nbr R i x).card ≤ v) :
    (prefixPairs R i).card ≤ (pairs (base R) R).card +
      2*((X R i).card*u + (L R i).card*v) := by
  classical
  let A := arrows R i (X R i) ∪ arrows R i (L R i)
  have ca : A.card ≤ (X R i).card*u + (L R i).card*v :=
    (card_union_le _ _).trans (Nat.add_le_add (arrow_bound a) (arrow_bound b))
  have inc : prefixPairs R i ⊆ pairs (base R) R ∪ A ∪ A.image Prod.swap := by
    rintro ⟨x,y⟩ h
    obtain ⟨s,p⟩ := mem_filter.mp h
    obtain ⟨f,g⟩ := mem_product.mp s
    by_cases inR : x ∈ R i ∨ y ∈ R i
    · have full : Par R x y := by
        intro j
        by_cases ji : j = i
        · rwa [ji]
        exact p j ji
      exact mem_union_left _ (mem_union_left _ (pair_iff.mpr ⟨f,g,full⟩))
    obtain ⟨nx,ny⟩ := not_or.mp inR
    rcases oriented four ai (mem_sdiff.mpr ⟨f,nx⟩) (mem_sdiff.mpr ⟨g,ny⟩) p with e|e
    · exact mem_union_left _ (mem_union_right _ e)
    · exact mem_union_right _ (mem_image.mpr ⟨(y,x),e,rfl⟩)
  have c := (card_le_card inc).trans (tresCard _ _ _)
  have f : (A.image Prod.swap).card ≤ A.card := card_image_le
  omega

theorem inOldBase (ok : Corta H R) (p : Near R i x y) : x ∈ base R := by
  by_contra g
  have sub : (univ : Finset Idx).erase i ⊆ occ R y := by
    intro a ha
    have ne := (mem_erase.mp ha).1
    exact mem_occ.mpr ((p a ne).resolve_left fun f => g (mem_biUnion.mpr ⟨a,mem_univ _,f⟩))
  have card := card_le_card sub
  rw [card_erase_of_mem (mem_univ _),seis] at card
  have := ok.2 y
  omega

theorem replaceMinimum (four : (act R).card = 4) (ai : i ∈ act R) (best : BestSix H R)
    (sat : (D R i).card = T) {Z F : Finset α}
    (zs : Z ⊆ quad R ∪ D R i) (zc : Z.card = T)
    (f : F ∈ H) (dis : Disjoint F Z) :
    (pairs (base R) R).card ≤ (pairs (base (cambia R i F)) (cambia R i F)).card := by
  have ok := best.1.1
  have u (a : α) : (occ (cambia R i F) a).card ≤ 4 ∧
        ((occ (cambia R i F) a).card = 4 → a ∈ (quad R ∪ D R i) \ Z) := by
    have c := cuenta R F i a
    have de := ok.2 a
    have n4 : (occ R a).card = 4 → a ∈ R i := fun h => quad_in four ai (es_quad.mpr h)
    by_cases inr : a ∈ R i
    · by_cases inside : a ∈ F
      · simp only [inr,inside,↓reduceIte] at c
        refine ⟨by omega,fun _ => mem_sdiff.mpr ⟨?_,disjoint_left.mp dis inside⟩⟩
        exact mem_union_left _ (es_quad.mpr (by omega))
      · simp only [inr,inside,↓reduceIte] at c
        exact ⟨by omega,fun _ => by omega⟩
    have bound : (occ R a).card ≠ 4 := fun g => inr (n4 g)
    by_cases inside : a ∈ F
    · simp only [inr,inside,↓reduceIte] at c
      refine ⟨by omega,fun _ => mem_sdiff.mpr ⟨?_,disjoint_left.mp dis inside⟩⟩
      exact mem_union_right _ (mem_sdiff.mpr ⟨es_alto.mpr (by omega),inr⟩)
    · simp only [inr,inside,↓reduceIte] at c
      exact ⟨by omega,fun _ => by omega⟩
  have ok' : Corta H (cambia R i F) := by
    refine ⟨?_,fun a => (u a).1⟩
    intro j
    unfold cambia
    split
    · exact f
    · exact ok.1 _
  have sub : quad (cambia R i F) ⊆ (quad R ∪ D R i) \ Z := fun a h =>
    (u a).2 (es_quad.mp h)
  have dn : Disjoint (quad R) (D R i) := disjoint_left.mpr fun _ q h =>
    (mem_sdiff.mp h).2 (quad_in four ai q)
  have sz := card_sdiff_add_card_eq_card zs
  rw [card_union_of_disjoint dn] at sz
  have cost := card_le_card sub
  have mn := best.1.2 _ ok'
  exact best.2 _ ok' (by omega)

theorem loss (four : (act R).card = 4) (ai : i ∈ act R) (best : BestSix H R)
    (sat : (D R i).card = T) (res : Resiste H (T+1))
    (qhalf : T / 2 ≤ (quad R).card) (whalf : (T+1) / 2 ≤ (W R i).card) :
    (pairs (base R) R).card + 2*((T / 2)*((T+1) / 2)) ≤ (prefixPairs R i).card := by
  classical
  obtain ⟨A,aq,ac⟩ := exists_subset_card_eq qhalf
  obtain ⟨B,bw,bc⟩ := exists_subset_card_eq whalf
  have bd : B ⊆ D R i := bw.trans (filter_subset _ _)
  have da : Disjoint A B := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp (bd b)).2 (quad_in four ai (aq a))
  have zc : (A ∪ B).card = T := by rw [card_union_of_disjoint da];omega
  obtain ⟨F,f,di⟩ := res (A ∪ B) (by omega)
  have mn := replaceMinimum four ai best sat (union_subset_union aq bd) zc f di
  let S := cambia R i F
  let E := pairs (base S) S
  let B0 := (A ×ˢ B) ∪ (B ×ˢ A)
  have pre {x y : α} (e : Par S x y) : Near R i x y := by
    intro j ji
    simpa [S,cambia,ji] using e j
  have direct {x y : α} (xa : x ∈ A) (yb : y ∈ B) : Par R x y := by
    intro j
    by_cases jh : j ∈ act R
    · exact .inl (quad_in four jh (aq xa))
    exact .inr (mem_occ.mp ((mem_filter.mp (bw yb)).2 (mem_sdiff.mpr ⟨mem_univ _,jh⟩)))
  have inc : E ∪ B0 ⊆ prefixPairs R i := by
    rintro ⟨x,y⟩ h
    have cp : Near R i x y := by
      rcases mem_union.mp h with e|z
      · exact pre (pair_iff.mp e).2.2
      rcases mem_union.mp z with a|b
      · obtain ⟨u,v⟩ := mem_product.mp a
        exact fun j _ => direct u v j
      · obtain ⟨u,v⟩ := mem_product.mp b
        exact fun j _ => (direct v u j).symm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨inOldBase best.1.1 cp,
      inOldBase best.1.1 (fun j n => (cp j n).symm)⟩,cp⟩
  have ex : Disjoint E B0 := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ h g
    have h' : x ∈ F ∨ y ∈ F := by simpa [S,cambia] using (pair_iff.mp h).2.2 i
    have xy : x ∈ A ∪ B ∧ y ∈ A ∪ B := by
      simp only [B0,mem_union,mem_product] at g
      simp only [mem_union]
      grind
    rcases h' with l|l
    · exact disjoint_left.mp di l xy.1
    · exact disjoint_left.mp di l xy.2
  have db : Disjoint (A ×ˢ B) (B ×ˢ A) :=
    disjoint_left.mpr fun _ h g => disjoint_left.mp da (mem_product.mp h).1 (mem_product.mp g).1
  have z := card_le_card inc
  rw [card_union_of_disjoint ex] at z
  have cnt : B0.card = 2*((T / 2)*((T+1) / 2)) := by
    rw [show B0 = (A ×ˢ B) ∪ (B ×ˢ A) from rfl,card_union_of_disjoint db,card_product,
      card_product,ac,bc,mul_comm ((T+1)/2),two_mul]
  rw [cnt] at z
  exact (Nat.add_le_add_right mn _).trans z

theorem compare (x y u v : ℕ) (size : T = 3*d+l) (gap : l+2*r < d)
    (weights : 2*x+y ≤ 2*l+3*r) (atX : u+x ≤ T+r)
    (atL : v+x ≤ d+l+r) :
    x*u+y*v < (T/2)*((T+1)/2) := by
  have round : T*T ≤ 4*((T/2)*((T+1)/2))+1 := by
    rcases (show T = 2*(T/2) ∧ (T+1)/2=T/2 ∨
      T = 2*(T/2)+1 ∧ (T+1)/2=T/2+1 by omega) with ⟨a,b⟩|⟨a,b⟩ <;>
      rw [b] <;> nlinarith only [congrArg (fun z : ℕ => z*z) a]
  have target : 4*(x*u+y*v)+T ≤ T*T := by
    by_cases tall : r ≤ x+y
    · have h1 := Nat.mul_le_mul_left x atX
      have h2 := Nat.mul_le_mul_left y (show 2*(v+x) ≤ T by omega)
      have h3 := Nat.mul_le_mul_left x tall
      have h4 := Nat.mul_le_mul_left T (show 2*(2*x+y)+1 ≤ T by omega)
      nlinarith only [h1,h2,h3,h4]
    · have h1 := Nat.mul_le_mul_left x (show 3*u ≤ 4*T by omega)
      have h2 := Nat.mul_le_mul_left y (show 3*v ≤ 4*T by omega)
      have h3 := Nat.mul_le_mul_left T (show 16*(x+y)+3 ≤ 3*T by omega)
      nlinarith only [h1,h2,h3]
  omega

/-- All four original active deletions have positive slack. -/
theorem positive (un : ∀ F ∈ H, F.card = 4*d+l) (res : Resiste H (3*d+l+1))
    (best : BestSix H R) (four : (act R).card = 4)
    (rq : (quad R).card+r = 3*d) (gap : l+2*r < d) (ai : i ∈ act R) :
    3*d+l < (D R i).card := by
  have lb : 3*d+l ≤ (D R i).card := intercambio res best.1 ai
  by_contra! up
  have sat := Nat.le_antisymm up lb
  have unif (i : Idx) := un (R i) (best.1.1.1 i)
  have pay := cota res un (by omega) best.1
  have allow : (pago R).card ≤ (quad R).card+r := by omega
  have tot := charge four ai unif
  have count : 2*(X R i).card + (L R i).card ≤ 2*l+3*r := by omega
  have w := leaves four ai
  have lo := loss four ai best sat res (by omega) (by omega)
  let u := 3*d+l+r-(X R i).card
  let v := d+l+r-(X R i).card
  have a (x : α) (h : x ∈ X R i) : (nbr R i x).card ≤ u := by
    have := xNbr four ai best.1.1 allow h
    dsimp [u];omega
  have b (x : α) (h : x ∈ L R i) : (nbr R i x).card ≤ v := by
    have := lNbr four ai best.1.1 unif h
    dsimp [v];omega
  have hi := excess four ai a b
  have c := compare (T:=3*d+l) _ _ u v rfl gap count (by dsimp [u];omega) (by dsimp [v];omega)
  omega

/-- This conclusion bounds the joint cost of all degree-four points and
all degree-two points in covering pairs, not just the first minimum. -/
theorem joint (un : ∀ F ∈ H, F.card = 4*d+l) (res : Resiste H (3*d+l+1))
    (best : BestSix H R) (four : (act R).card = 4)
    (rq : (quad R).card+r = 3*d) (gap : l+2*r < d) :
    (pago R).card + 3 ≤ 3*d ∧ 3 ≤ r := by
  classical
  have co : (inact R).card = 2 := by have := seis_act R;omega
  have t := sum_le_sum (s := base R) (fun x _ => precio best.1.1 four.ge x)
  simp only [sum_add_distrib,← mul_sum] at t
  have u (i : Idx) := un (R i) (best.1.1.1 i)
  have all := incidencias u univ
  rw [seis] at all
  simp only [univ_inter] at all
  have eq : (base R).filter (fun i => i ∈ pago R) = pago R := by
    ext i;rw [mem_filter];exact ⟨And.right,fun e => ⟨(mem_filter.mp e).1,e⟩⟩
  rw [fuera,← card_filter,eq,all,incidencias u (inact R),four,co] at t
  have v := sum_le_sum (s:=act R) (fun i hi =>
    show 3*d+l+1 ≤ (altos R \ R i).card from positive un res best four rq gap hi)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,four] at v
  have sq : quad R ⊆ pago R := fun _ h => paga.mpr (.inl (es_quad.mp h))
  have s := card_le_card sq
  omega

#print axioms charge
#print axioms leaves
#print axioms xNbr
#print axioms lNbr
#print axioms oriented
#print axioms excess
#print axioms replaceMinimum
#print axioms loss
#print axioms compare
#print axioms positive
#print axioms joint
end Slack
