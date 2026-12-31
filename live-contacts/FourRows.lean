import ThreeFamilies

/-!
Four fixed rows and three classes of actual replies.
The family and its ground type may be infinite.  A projected row is finite.
-/

namespace CrossTraces
open Finset Cobertura Amplitud

/-- Labels keep the four positions distinct even if rows coincide. -/
structure Frame (α : Type*) where
  a : Finset α
  b : Finset α
  c : Finset α
  d : Finset α

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)} {U V W F G J : Finset α}
variable {K : Frame α} {x y : α} {T p : ℕ}

def Frame.In (K : Frame α) (H : Set (Finset α)) : Prop :=
  K.a ∈ H ∧ K.b ∈ H ∧ K.c ∈ H ∧ K.d ∈ H

def Frame.deg (K : Frame α) (x : α) : ℕ := grado K.a K.b K.c K.d x

def Frame.covers (K : Frame α) (x y : α) : Prop :=
  (x ∈ K.a ∨ y ∈ K.a) ∧ (x ∈ K.b ∨ y ∈ K.b) ∧
  (x ∈ K.c ∨ y ∈ K.c) ∧ (x ∈ K.d ∨ y ∈ K.d)

def Frame.high (K : Frame α) : Finset α :=
  (K.a ∪ K.b ∪ K.c ∪ K.d).filter fun z => 3 ≤ K.deg z

def Frame.doubles (K : Frame α) : Finset α := Cuaterna.zona K.a K.b K.c K.d 2

@[simp] theorem high_mem : x ∈ K.high ↔ 3 ≤ K.deg x := by
  rw [Frame.high,mem_filter]
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  by_contra ng
  simp only [mem_union,not_or] at ng
  simp [Frame.deg,grado,ind,ng.1.1.1,ng.1.1.2,ng.1.2,ng.2] at e

@[simp] theorem doubles_mem : x ∈ K.doubles ↔ K.deg x = 2 :=
  Cuaterna.pertenece (by decide)

omit [DecidableEq α] in
theorem Frame.covers.flip (h : K.covers x y) : K.covers y x :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩

private theorem unit (A : Finset α) (z : α) : ind A z ≤ 1 := by
  unfold ind
  split <;> omega

private theorem at_least (A : Finset α) (h : x ∈ A ∨ y ∈ A) :
    1 ≤ ind A x + ind A y := by
  rcases h with e|e <;> simp [ind,e]

theorem Frame.covers.weight (h : K.covers x y) : 4 ≤ K.deg x + K.deg y := by
  have a := at_least _ h.1
  have b := at_least _ h.2.1
  have c := at_least _ h.2.2.1
  have d := at_least _ h.2.2.2
  unfold Frame.deg grado
  omega

/-- Assign each covering pair of doubles to at least one of the three sets.
Overlap is allowed. Doubles without a complementary double need not be assigned. -/
def Assigned (K : Frame α) (U V W : Finset α) : Prop :=
  ∀ x y, K.covers x y → x ∈ K.doubles → y ∈ K.doubles →
    (x ∈ U ∧ y ∈ U) ∨ (x ∈ V ∧ y ∈ V) ∨ (x ∈ W ∧ y ∈ W)

/-- The double supports ab and cd share a block, and likewise after permutation. -/
def Frame.block (K : Frame α) (B : Finset α) :=
  K.doubles.filter fun z => ind K.a z = ind B z

theorem three_blocks (K : Frame α) :
    Assigned K (K.block K.b) (K.block K.c) (K.block K.d) := by
  intro x y h hx hy
  simp only [Frame.block,mem_filter,hx,hy,true_and]
  have a := at_least _ h.1
  have b := at_least _ h.2.1
  have c := at_least _ h.2.2.1
  have d := at_least _ h.2.2.2
  have ax := unit K.a x
  have bx := unit K.b x
  have cx := unit K.c x
  have dx := unit K.d x
  rw [doubles_mem, Frame.deg,grado] at hx hy
  omega

theorem blocks_cover (K : Frame α) :
    K.doubles ⊆ K.block K.b ∪ K.block K.c ∪ K.block K.d := by
  intro x hx
  simp only [Frame.block,mem_filter,mem_union,hx,true_and]
  have ax := unit K.a x
  have bx := unit K.b x
  have cx := unit K.c x
  have dx := unit K.d x
  rw [doubles_mem,Frame.deg,grado] at hx
  omega

/-- This predicate may hold outside the four rows when a point covers all four.
Unassigned doubles with a high partner are always eligible. -/
def Residual (K : Frame α) (U V W : Finset α) (z : α) : Prop :=
  z ∉ K.high ∧ z ∉ U ∧ z ∉ V ∧ z ∉ W ∧ ∃ t, K.covers z t

noncomputable def trace (K : Frame α) (U V W F : Finset α) : Finset α := by
  classical
  exact F.filter (Residual K U V W)

@[simp] theorem trace_mem : x ∈ trace K U V W F ↔ x ∈ F ∧ Residual K U V W x := by
  classical
  exact mem_filter

theorem trace_sub : trace K U V W F ⊆ F :=
  fun _ h => (trace_mem.mp h).1

theorem trace_low (all : K.doubles ⊆ U ∪ V ∪ W) (h : x ∈ trace K U V W F) :
    K.deg x ≤ 1 := by
  obtain ⟨_,a,b,c,d,_⟩ := trace_mem.mp h
  have n : x ∉ K.doubles := by
    intro dx
    have := all dx
    simp [b,c,d] at this
  rw [doubles_mem] at n
  rw [high_mem] at a
  omega

/-- Images of actual rows avoiding the specified set. -/
def Proj (H : Set (Finset α)) (Z : Finset α) (f : Finset α → Finset α) :
    Set (Finset α) := {X | ∃ G ∈ H, Disjoint G Z ∧ X = f G}

omit [DecidableEq α] in
theorem projected_nonempty {f : Finset α → Finset α} (hr : Resiste H (T+1))
    (sz : U.card ≤ T) : (Proj H U f).Nonempty := by
  obtain ⟨G,g,gu⟩ := hr U (by omega)
  exact ⟨f G,G,g,gu,rfl⟩

theorem projected_hits {f : Finset α → Finset α} (sub : ∀ F, f F ⊆ F)
    (h : Hits (Proj H U f) V) : Hits H (U ∪ V) := by
  intro F e
  by_cases d : Disjoint F U
  · obtain ⟨a,ha⟩ := h (f F) ⟨F,e,d,rfl⟩
    obtain ⟨af,av⟩ := mem_inter.mp ha
    exact ⟨a,mem_inter.mpr ⟨sub F af,mem_union_right _ av⟩⟩
  obtain ⟨a,af,au⟩ := not_disjoint_iff.mp d
  exact ⟨a,mem_inter.mpr ⟨af,mem_union_left _ au⟩⟩

theorem projected_lower {f : Finset α → Finset α} (sub : ∀ F, f F ⊆ F)
    (hr : Resiste H (T+1)) (h : Number (Proj H U f) p) : T+1 ≤ U.card + p := by
  obtain ⟨X,c,hx⟩ := h.2
  have := lower_of_hits hr (projected_hits sub hx)
  have := card_union_le U X
  omega

theorem projected_empty {f : Finset α → Finset α}
    (h : ¬(Proj H U f).Nonempty) : Hits H U := by
  intro F e
  by_contra n
  have d : Disjoint F U :=
    disjoint_left.mpr fun x a b => n ⟨x,mem_inter.mpr ⟨a,b⟩⟩
  exact h ⟨f F,F,e,d,rfl⟩

private theorem seven (hp : P7 H) (hK : K.In H) (f : F ∈ H) (g : G ∈ H) (j : J ∈ H) :
    ∃ x y, K.covers x y ∧ (x ∈ F ∨ y ∈ F) ∧ (x ∈ G ∨ y ∈ G) ∧ (x ∈ J ∨ y ∈ J) := by
  let L : Finset (Finset α) := {K.a,K.b,K.c,K.d,F,G,J}
  have sub : (L : Set (Finset α)) ⊆ H := by
    obtain ⟨a,b,c,d⟩ := hK
    intro E hE
    simp only [L,mem_coe,mem_insert,mem_singleton] at hE
    rcases hE with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have sz : L.card ≤ 7 := by
    unfold L
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right (by simp) _)) _)) _)) _)) _)) _)
  obtain ⟨x,y,h⟩ := hp L sub sz
  exact ⟨x,y,⟨h K.a (by simp [L]),h K.b (by simp [L]),h K.c (by simp [L]),
    h K.d (by simp [L])⟩,h F (by simp [L]),h G (by simp [L]),h J (by simp [L])⟩

/-- A two-point cover for the four fixed rows and three additional rows. -/
def Covered (K : Frame α) (F G J : Finset α) : Prop :=
  ∃ x y, K.covers x y ∧ (x ∈ F ∨ y ∈ F) ∧ (x ∈ G ∨ y ∈ G) ∧ (x ∈ J ∨ y ∈ J)

theorem covered_trace (cover : Covered K F G J) (pack : Assigned K U V W)
    (fu : Disjoint F (K.high ∪ U))
    (gv : Disjoint G (K.high ∪ V))
    (jw : Disjoint J (K.high ∪ W)) :
    ∃ a, a ∈ trace K U V W F ∧ a ∈ trace K U V W G ∧ a ∈ trace K U V W J := by
  obtain ⟨x,y,cov,hf,hg,hj⟩ := cover
  have same {z t : α} (ht : t ∈ K.high) (zt : K.covers z t)
      (fa : z ∈ F ∨ t ∈ F) (ga : z ∈ G ∨ t ∈ G) (ja : z ∈ J ∨ t ∈ J) :
      ∃ a, a ∈ trace K U V W F ∧ a ∈ trace K U V W G ∧ a ∈ trace K U V W J := by
    have fz := fa.resolve_right (fun m => disjoint_left.mp fu m (mem_union_left _ ht))
    have gz := ga.resolve_right (fun m => disjoint_left.mp gv m (mem_union_left _ ht))
    have jz := ja.resolve_right (fun m => disjoint_left.mp jw m (mem_union_left _ ht))
    have ok : Residual K U V W z :=
      ⟨fun h => disjoint_left.mp fu fz (mem_union_left _ h),
       fun h => disjoint_left.mp fu fz (mem_union_right _ h),
       fun h => disjoint_left.mp gv gz (mem_union_right _ h),
       fun h => disjoint_left.mp jw jz (mem_union_right _ h),t,zt⟩
    exact ⟨z,trace_mem.mpr ⟨fz,ok⟩,trace_mem.mpr ⟨gz,ok⟩,trace_mem.mpr ⟨jz,ok⟩⟩
  by_cases hx : x ∈ K.high
  · exact same hx cov.flip hf.symm hg.symm hj.symm
  by_cases hy : y ∈ K.high
  · exact same hy cov hf hg hj
  rw [high_mem] at hx hy
  have wt := cov.weight
  rcases pack x y cov (doubles_mem.mpr (by omega)) (doubles_mem.mpr (by omega)) with
    hu|hv|hw
  · rcases hf with yy|yy
    · exact False.elim (disjoint_left.mp fu yy (mem_union_right _ hu.1))
    · exact False.elim (disjoint_left.mp fu yy (mem_union_right _ hu.2))
  · rcases hg with yy|yy
    · exact False.elim (disjoint_left.mp gv yy (mem_union_right _ hv.1))
    · exact False.elim (disjoint_left.mp gv yy (mem_union_right _ hv.2))
  · rcases hj with yy|yy
    · exact False.elim (disjoint_left.mp jw yy (mem_union_right _ hw.1))
    · exact False.elim (disjoint_left.mp jw yy (mem_union_right _ hw.2))

/-- For three rows avoiding all high points, requiring the trace condition
for every compatible assignment is exactly the restricted covering problem.
No assertion is made for added rows that hit the high points. -/
theorem covered_iff (fc : Disjoint F K.high) (gc : Disjoint G K.high)
    (jc : Disjoint J K.high) :
    Covered K F G J ↔
      ∀ U V W, Assigned K U V W → Disjoint F (K.high ∪ U) →
      Disjoint G (K.high ∪ V) → Disjoint J (K.high ∪ W) →
      ∃ a, a ∈ trace K U V W F ∧ a ∈ trace K U V W G ∧ a ∈ trace K U V W J := by
  constructor
  · intro cover U V W
    exact covered_trace cover
  intro every
  by_contra no
  have pack : Assigned K (K.doubles \ F) (K.doubles \ G) (K.doubles \ J) := by
    intro x y cov xd yd
    have bad : ¬((x ∈ F ∨ y ∈ F) ∧ (x ∈ G ∨ y ∈ G) ∧ (x ∈ J ∨ y ∈ J)) :=
      fun h => no ⟨x,y,cov,h⟩
    simp only [mem_sdiff,xd,yd,true_and]
    grind
  obtain ⟨a,af,ag,aj⟩ := every _ _ _ pack
    (disjoint_union_right.mpr ⟨fc,sdiff_disjoint.symm⟩)
    (disjoint_union_right.mpr ⟨gc,sdiff_disjoint.symm⟩)
    (disjoint_union_right.mpr ⟨jc,sdiff_disjoint.symm⟩)
  obtain ⟨fa,_,_,_,_,b,cov⟩ := trace_mem.mp af
  exact no ⟨a,b,cov,.inl fa,.inl (trace_sub ag),.inl (trace_sub aj)⟩

/-- The operative assertion on actual rows. -/
theorem three_replies (hp : P7 H) (hK : K.In H) (pack : Assigned K U V W)
    (f : F ∈ H) (fu : Disjoint F (K.high ∪ U))
    (g : G ∈ H) (gv : Disjoint G (K.high ∪ V))
    (j : J ∈ H) (jw : Disjoint J (K.high ∪ W)) :
    ∃ a, a ∈ trace K U V W F ∧ a ∈ trace K U V W G ∧ a ∈ trace K U V W J := by
  exact covered_trace (seven hp hK f g j) pack fu gv jw

theorem three_projections (hp : P7 H) (hK : K.In H) (pack : Assigned K U V W) :
    Cross (Proj H (K.high ∪ U) (trace K U V W))
          (Proj H (K.high ∪ V) (trace K U V W))
          (Proj H (K.high ∪ W) (trace K U V W)) := by
  rintro X ⟨F,f,fu,rfl⟩ Y ⟨G,g,gv,rfl⟩ Z ⟨J,j,jw,rfl⟩
  exact three_replies hp hK pack f fu g gv j jw

/-- A single global transversal for every pair of actual replies.
The first class of replies may be empty. No bound on the other vetoes is used. -/
theorem fixed_transversal (hp : P7 H) (hK : K.In H) (pack : Assigned K U V W)
    (g : G ∈ H) (gv : Disjoint G (K.high ∪ V))
    (j : J ∈ H) (jw : Disjoint J (K.high ∪ W)) :
    Hits H (K.high ∪ U ∪ (trace K U V W G ∩ trace K U V W J)) :=
  projected_hits (fun _ => trace_sub)
    ((three_projections hp hK pack).pair
      (Y := trace K U V W G) (Z := trace K U V W J)
      ⟨G,g,gv,rfl⟩ ⟨J,j,jw,rfl⟩)

#print axioms three_blocks
#print axioms blocks_cover
#print axioms covered_trace
#print axioms covered_iff
#print axioms three_replies
#print axioms three_projections
#print axioms fixed_transversal

end CrossTraces
